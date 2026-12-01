// Copyright 2022 VMware, Inc.
// SPDX-License-Identifier: MIT
#![allow(unused_imports)]
use vstd::prelude::*;

verus! {

pub struct Execution<T> {
    pub nat_to_state: spec_fn(nat) -> T,
}

impl<T> Execution<T> {
    pub open spec fn head(self) -> T {
        (self.nat_to_state)(0)
    }

    pub open spec fn head_next(self) -> T {
        (self.nat_to_state)(1)
    }

    pub open spec fn suffix(self, pos: nat) -> Self {
        Execution {
            nat_to_state: |i: nat| (self.nat_to_state)(i + pos),
        }
    }
}

pub type StatePred<T> = spec_fn(T) -> bool;

pub type ActionPred<T> = spec_fn(T, T) -> bool;

#[verifier(reject_recursive_types(T))]
pub struct TempPred<T> {
    pub pred: spec_fn(Execution<T>) -> bool,
}

impl<T> TempPred<T> {
    pub open spec fn new(pred: spec_fn(Execution<T>) -> bool) -> Self {
        TempPred {
            pred: pred,
        }
    }

    pub open spec fn satisfied_by(self, execution: Execution<T>) -> bool {
        (self.pred)(execution)
    }

    // We specify all infix operators for temporal logic as TempPred methods to aid readability

    // `/\` for temporal predicates in TLA+ (i.e., `&&` in Verus).
    pub open spec fn and(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) && other.satisfied_by(ex))
    }

    // `\/` for temporal predicates in TLA+ (i.e., `||` in Verus).
    pub open spec fn or(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) || other.satisfied_by(ex))
    }

    // `=>` for temporal predicates in TLA+ (i.e., `==>` in Verus).
    pub open spec fn implies(self, other: Self) -> Self {
        TempPred::new(|ex: Execution<T>| self.satisfied_by(ex) ==> other.satisfied_by(ex))
    }

    // `~>` for temporal predicates in TLA+.
    // Returns a temporal predicate that is satisfied
    // iff it is always the case that `self` getting satisfied implies `other` eventually getting satisfied.
    //
    // Defined in 3.2.3.
    pub open spec fn leads_to(self, other: Self) -> Self {
        always(self.implies(eventually(other)))
    }

    // `|=` for temporal predicates in TLA+.
    pub open spec fn entails(self, other: Self) -> bool {
        valid(self.implies(other))
    }
}

pub open spec fn lift_state<T>(state_pred: StatePred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| state_pred(ex.head()))
}

pub open spec fn lift_state_prime<T>(state_pred: StatePred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| state_pred(ex.head_next()))
}

pub open spec fn lift_action<T>(action_pred: ActionPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| action_pred(ex.head(), ex.head_next()))
}

// `[]` for temporal predicates in TLA+.
// Returns a temporal predicate that is satisfied iff `temp_pred` is satisfied on every suffix of the execution.
//
// Defined in 3.1.
pub open spec fn always<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

// `<>` for temporal predicates in TLA+.
// Returns a temporal predicate that is satisfied iff `temp_pred` is satisfied on at least one suffix of the execution.
//
// Defined in 3.2.1.
pub open spec fn eventually<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |i: nat| #[trigger] temp_pred.satisfied_by(ex.suffix(i)))
}

// `'` (prime) for temporal predicates in TLA+.
// Returns a temporal predicate that is satisfied iff `temp_pred` is satisfied on the suffix execution starting from the next state.
pub open spec fn later<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.satisfied_by(ex.suffix(1)))
}

// `~` for temporal predicates in TLA+ (i.e., `!` in Verus).
pub open spec fn not<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| !temp_pred.satisfied_by(ex))
}

// `\A` for temporal predicates in TLA+ (i.e., `forall` in Verus).
pub open spec fn tla_forall<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| forall |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
}

// `\E` for temporal predicates in TLA+ (i.e., `exists` in Verus).
pub open spec fn tla_exists<T, A>(a_to_temp_pred: spec_fn(A) -> TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| exists |a: A| #[trigger] a_to_temp_pred(a).satisfied_by(ex))
}

pub open spec fn stable<T>(temp_pred: TempPred<T>) -> TempPred<T> {
    TempPred::new(|ex: Execution<T>| temp_pred.implies(always(temp_pred)).satisfied_by(ex))
}

// `|=` for temporal predicates in TLA+.
// Returns true iff `temp_pred` is satisfied by all possible executions (behaviors).
//
// Defined in 3.3.
pub open spec fn valid<T>(temp_pred: TempPred<T>) -> bool {
    forall |ex: Execution<T>| temp_pred.satisfied_by(ex)
}

pub open spec fn true_pred<T>() -> TempPred<T> {
    lift_state(|s: T| true)
}

pub open spec fn false_pred<T>() -> TempPred<T> {
    not(true_pred())
}

// Returns a state predicate that is satisfied
// iff `action_pred` can be satisfied by any possible following state and the current state
//
// enabled() is used for checking whether a particular action is enabled at this **state**
//
// Note: it says whether the action *can possibly* happen, rather than whether the action *actually does* happen!
pub open spec fn enabled<T>(action_pred: ActionPred<T>) -> StatePred<T> {
    |s: T| exists |s_prime: T| #[trigger] action_pred(s, s_prime)
}

// Returns a temporal predicate that is satisfied
// iff `always(lift_state(state_pred))` getting satisfied leads to `lift_action(action_pred)` getting satisfied.
//
// It says whether it is *always* the case that if the state predicate *always* holds, the action *eventually* happens.
//
// This is the same as `<>[]P => []<>A`, as shown for weak fairness below:
// the action happens *infinitely often* if the state predicate holds *from some point on*.
pub open spec fn generalized_weak_fairness<T>(state_pred: StatePred<T>, action_pred: ActionPred<T>) -> TempPred<T> {
    always(lift_state(state_pred)).leads_to(lift_action(action_pred))
}

// Returns a temporal predicate that is satisfied
// iff `always(lift_state(enabled(action_pred)))` getting satisfied leads to `lift_action(action_pred)` getting satisfied.
//
// It says whether it is *always* the case that if the action is *always* enabled, the action *eventually* happens.
//
// Defined in 5.3 in a different form.
// We can prove the two forms are the same:
//    []E(A) ~> A
// == []([]E(A) => <>A)
// == [](~[]E(A) \/ <>A)
// == [](~~<>~E(A) \/ <>A)  <--- apply always_to_eventually
// == [](<>~E(A) \/ <>A)
// == []<>(~E(A) \/ A)      <--- apply eventually_or
// == []<>~E(A) \/ []<>A    <--- apply always_eventually_distrib
// == []<>A \/ []<>~E(A)
// == <>[]E(A) => []<>A
pub open spec fn weak_fairness<T>(action_pred: ActionPred<T>) -> TempPred<T> {
    generalized_weak_fairness(enabled(action_pred), action_pred)
}

// Returns a temporal predicate that is satisfied
// iff `always(eventually(lift_state(state_pred)))` getting satisfied implies `always(eventually(lift_action(action_pred)))` getting satisfied.
//
// It says whether the action happens *infinitely often* if the state predicate holds *infinitely often*.
pub open spec fn generalized_strong_fairness<T>(state_pred: StatePred<T>, action_pred: ActionPred<T>) -> TempPred<T> {
    always(eventually(lift_state(state_pred))).implies(always(eventually(lift_action(action_pred))))
}

// Returns a temporal predicate that is satisfied
// iff `always(eventually(lift_state(enabled(action_pred))))` getting satisfied implies `always(eventually(lift_action(action_pred)))` getting satisfied.
//
// It says whether the action happens *infinitely often* if the action is enabled *infinitely often*.
pub open spec fn strong_fairness<T>(action_pred: ActionPred<T>) -> TempPred<T> {
    generalized_strong_fairness(enabled(action_pred), action_pred)
}

// `⋅` for actions in TLA+.
// Returns an action predicate that is satisfied iff an `a` step followed by a `b` step leads from the current state to the next state.
pub open spec fn action_compose<T>(a: ActionPred<T>, b: ActionPred<T>) -> ActionPred<T> {
    |s: T, s_prime: T| exists |u: T| #[trigger] a(s, u) && b(u, s_prime)
}

// Returns an action predicate that is satisfied iff exactly `k` `a` steps lead from the current state to the next state.
pub open spec fn action_repeat<T>(a: ActionPred<T>, k: nat) -> ActionPred<T>
    decreases k,
{
    if k == 0 {
        |s: T, s_prime: T| s_prime == s
    } else {
        action_compose(a, action_repeat(a, (k - 1) as nat))
    }
}

// Returns an action predicate that is satisfied iff any finite number of `a` steps (possibly zero) lead from the current state to the next state.
pub open spec fn action_star<T>(a: ActionPred<T>) -> ActionPred<T> {
    |s: T, s_prime: T| exists |k: nat| #[trigger] action_repeat(a, k)(s, s_prime)
}

// Returns a state predicate that is satisfied
// iff any finite number of `next` steps can lead from the current state to a state where `action_pred` is enabled.
//
// can_enable() is used for checking whether the system can make a particular action enabled from this **state**
//
// Note: it says whether the action *can possibly* get enabled, rather than whether the action *actually does* get enabled!
// `next` should be exactly the next-state relation of the system, because a looser `next` can enable more actions.
pub open spec fn can_enable<T>(next: ActionPred<T>, action_pred: ActionPred<T>) -> StatePred<T> {
    enabled(action_compose(action_star(next), |s: T, s_prime: T| next(s, s_prime) && action_pred(s, s_prime)))
}

// Returns a temporal predicate that is satisfied
// iff `always(eventually(lift_state(can_enable(next, action_pred))))` getting satisfied implies `always(eventually(lift_action(action_pred)))` getting satisfied.
//
// It says whether the action happens *infinitely often* if the system can enable the action *infinitely often*.
// Unlike strong fairness, it applies even if the action never actually gets enabled.
//
// Defined in "Fairness and Hyperfairness" (Lamport, 2000).
pub open spec fn hyperfairness<T>(next: ActionPred<T>, action_pred: ActionPred<T>) -> TempPred<T> {
    generalized_strong_fairness(can_enable(next, action_pred), action_pred)
}

}
