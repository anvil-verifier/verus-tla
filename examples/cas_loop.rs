// A termination proof for CAS loops.
//
// Model: threads share an atomic counter `x`, and each thread runs
//
//     loop {
//         let mut prev = x.load();                    // Load
//         loop {
//             let new = prev + 1;                     // Compute
//             match x.compare_exchange(prev, new) {   // Cas
//                 Ok(_) => break,
//                 Err(current) => prev = current,
//             }
//         }
//         completed += 1;
//     }
//
// The inner loop is `x.fetch_update(|v| Some(v + 1))`. Each line marked with a
// program counter is one atomic step, and steps of different threads
// interleave.
//
// Weak or strong fairness of a thread's successful CAS is not enough: another
// thread can always change the counter while the thread is between its read
// and its CAS, so the successful CAS is never enabled. Under hyperfairness of
// each thread's successful CAS, every call of every thread returns.
//
// This demonstrates `hf1`, `can_enable_unfold`, and
// `spec_entails_tla_forall_apply`.
#![allow(unused_imports)]
use verus_temporal_logic::action::*;
use verus_temporal_logic::defs::*;
use verus_temporal_logic::rules::*;
use vstd::prelude::*;

verus! {

type Tid = int;

enum Pc { Load, Compute, Cas }

struct Thread {
    pc: Pc,
    prev: nat,
    completed: nat,
}

struct ProgramState {
    value: nat,
    threads: Map<Tid, Thread>,
}

spec fn thread_steps(tid: Tid, s: ProgramState, s_prime: ProgramState) -> bool {
    ||| load().forward(tid)(s, s_prime)
    ||| compute().forward(tid)(s, s_prime)
    ||| cas_succeeds().forward(tid)(s, s_prime)
    ||| cas_fails().forward(tid)(s, s_prime)
}

spec fn next() -> ActionPred<ProgramState> {
    |s, s_prime: ProgramState| {
        ||| exists |tid: Tid| #[trigger] thread_steps(tid, s, s_prime)
        ||| stutter().forward(())(s, s_prime)
    }
}

spec fn load() -> Action<ProgramState, Tid, ()> {
    Action {
        precondition: |tid: Tid, s: ProgramState| {
            s.threads.contains_key(tid) && s.threads[tid].pc is Load
        },
        transition: |tid: Tid, s: ProgramState| {
            (ProgramState {
                threads: s.threads.insert(tid, Thread { pc: Pc::Compute, prev: s.value, ..s.threads[tid] }),
                ..s
            }, ())
        },
    }
}

spec fn compute() -> Action<ProgramState, Tid, ()> {
    Action {
        precondition: |tid: Tid, s: ProgramState| {
            s.threads.contains_key(tid) && s.threads[tid].pc is Compute
        },
        transition: |tid: Tid, s: ProgramState| {
            (ProgramState {
                threads: s.threads.insert(tid, Thread { pc: Pc::Cas, ..s.threads[tid] }),
                ..s
            }, ())
        },
    }
}

spec fn cas_succeeds() -> Action<ProgramState, Tid, ()> {
    Action {
        precondition: |tid: Tid, s: ProgramState| {
            s.threads.contains_key(tid) && s.threads[tid].pc is Cas && s.threads[tid].prev == s.value
        },
        transition: |tid: Tid, s: ProgramState| {
            (ProgramState {
                value: s.value + 1,
                threads: s.threads.insert(tid, Thread { pc: Pc::Load, completed: s.threads[tid].completed + 1, ..s.threads[tid] }),
            }, ())
        },
    }
}

spec fn cas_fails() -> Action<ProgramState, Tid, ()> {
    Action {
        precondition: |tid: Tid, s: ProgramState| {
            s.threads.contains_key(tid) && s.threads[tid].pc is Cas && s.threads[tid].prev != s.value
        },
        transition: |tid: Tid, s: ProgramState| {
            (ProgramState {
                threads: s.threads.insert(tid, Thread { pc: Pc::Compute, prev: s.value, ..s.threads[tid] }),
                ..s
            }, ())
        },
    }
}

spec fn stutter() -> Action<ProgramState, (), ()> {
    Action {
        precondition: |input: (), s: ProgramState| { true },
        transition: |input: (), s: ProgramState| { (s, ()) },
    }
}

// The thread has returned from exactly `n` calls.
spec fn completed(tid: Tid, n: nat) -> StatePred<ProgramState> {
    |s: ProgramState| s.threads.contains_key(tid) && s.threads[tid].completed == n
}

// The number of steps for the thread to reach a state where its successful
// CAS is enabled, if no other thread takes a step in the meantime.
spec fn steps_to_cas_success(tid: Tid, s: ProgramState) -> nat {
    let thread = s.threads[tid];
    match thread.pc {
        Pc::Load => 2,
        Pc::Compute => if thread.prev == s.value { 1 } else { 3 },
        Pc::Cas => if thread.prev == s.value { 0 } else { 2 },
    }
}

proof fn next_can_enable_cas_success(tid: Tid, s: ProgramState)
    requires s.threads.contains_key(tid),
    ensures can_enable(next(), cas_succeeds().forward(tid))(s),
    decreases steps_to_cas_success(tid, s),
{
    let thread = s.threads[tid];
    if thread.pc is Cas && thread.prev == s.value {
        let s_prime = (cas_succeeds().transition)(tid, s).0;
        let (n, a) = (next(), cas_succeeds().forward(tid));
        let next_and_cas_succeeds = |s: ProgramState, s_prime: ProgramState| n(s, s_prime) && a(s, s_prime);
        assert(thread_steps(tid, s, s_prime));
        assert(next_and_cas_succeeds(s, s_prime));
        assert(enabled(next_and_cas_succeeds)(s));
    } else {
        // Take the thread's own step, which gets closer to enabling its successful CAS.
        let s_prime = match thread.pc {
            Pc::Load => (load().transition)(tid, s).0,
            Pc::Compute => (compute().transition)(tid, s).0,
            Pc::Cas => (cas_fails().transition)(tid, s).0,
        };
        assert(thread_steps(tid, s, s_prime));
        assert(next()(s, s_prime));
        next_can_enable_cas_success(tid, s_prime);
    }
    can_enable_unfold(next(), cas_succeeds().forward(tid), s);
}

// Every call of every thread returns. This holds from any state, so the model
// needs no initial condition.
proof fn every_cas_loop_terminates(model: TempPred<ProgramState>)
    requires
        model.entails(always(lift_action(next()))),
        model.entails(tla_forall(|tid: Tid| hyperfairness(next(), cas_succeeds().forward(tid)))),
    ensures
        forall |tid: Tid, n: nat| model.entails(
            lift_state(#[trigger] completed(tid, n)).leads_to(lift_state(completed(tid, (n + 1) as nat)))
        ),
{
    assert forall |tid: Tid, n: nat| model.entails(
        lift_state(#[trigger] completed(tid, n)).leads_to(lift_state(completed(tid, (n + 1) as nat)))
    ) by {
        assert forall |s: ProgramState| #[trigger] completed(tid, n)(s) implies can_enable(next(), cas_succeeds().forward(tid))(s) by {
            next_can_enable_cas_success(tid, s);
        }
        spec_entails_tla_forall_apply(model, |tid: Tid| hyperfairness(next(), cas_succeeds().forward(tid)), tid);
        hf1(model, next(), cas_succeeds().forward(tid), completed(tid, n), completed(tid, (n + 1) as nat));
    }
}

fn main() {}

}
