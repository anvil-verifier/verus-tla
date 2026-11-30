// Copyright 2022 VMware, Inc.
// SPDX-License-Identifier: MIT
#![allow(unused_imports)]
use crate::defs::*;
use vstd::map_lib::*;
use vstd::prelude::*;

verus! {

// The lemmas in this module are proved from the semantics of the (opaque) temporal operators.
broadcast use group_tla_semantics;

proof fn later_unfold_ex<T>(ex: Execution<T>, p: TempPred<T>)
    requires later(p).satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(1)),
{}

proof fn always_unfold_ex<T>(ex: Execution<T>, p: TempPred<T>)
    requires always(p).satisfied_by(ex),
    ensures forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)),
{}

proof fn eventually_unfold_ex<T>(ex: Execution<T>, p: TempPred<T>)
    requires eventually(p).satisfied_by(ex),
    ensures exists |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)),
{}

proof fn not_eventually_unfold_ex<T>(ex: Execution<T>, p: TempPred<T>)
    requires not(eventually(p)).satisfied_by(ex),
    ensures forall |i| !p.satisfied_by(#[trigger] ex.suffix(i))
{}

proof fn stable_unfold_ex<T>(ex: Execution<T>, p: TempPred<T>)
    requires stable(p).satisfied_by(ex),
    ensures p.satisfied_by(ex) ==> forall |i| p.satisfied_by(#[trigger] ex.suffix(i)),
{}

proof fn leads_to_unfold_ex<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires p.leads_to(q).satisfied_by(ex),
    ensures forall |i: nat| p.implies(eventually(q)).satisfied_by(#[trigger] ex.suffix(i)),
{
    always_unfold_ex::<T>(ex, p.implies(eventually(q)));
}

proof fn weak_fairness_unfold_ex<T>(ex: Execution<T>, p: ActionPred<T>)
    requires weak_fairness(p).satisfied_by(ex),
    ensures forall |i| always(lift_state(enabled(p))).implies(eventually(lift_action(p))).satisfied_by(#[trigger] ex.suffix(i)),
{
    leads_to_unfold_ex::<T>(ex, always(lift_state(enabled(p))), lift_action(p));
}

proof fn always_lift_state_unfold_ex<T>(ex: Execution<T>, p: StatePred<T>)
    requires always(lift_state(p)).satisfied_by(ex),
    ensures forall |i| p(#[trigger] ex.suffix(i).head()),
{
    always_unfold_ex::<T>(ex, lift_state(p));
}

proof fn always_lift_action_unfold_ex<T>(ex: Execution<T>, p: ActionPred<T>)
    requires always(lift_action(p)).satisfied_by(ex),
    ensures forall |i| p(#[trigger] ex.suffix(i).head(), ex.suffix(i).head_next()),
{
    always_unfold_ex::<T>(ex, lift_action(p));
}

proof fn tla_forall_unfold_ex<T, A>(ex: Execution<T>, a_to_p: spec_fn(A) -> TempPred<T>)
    requires tla_forall(a_to_p).satisfied_by(ex),
    ensures forall |a| #[trigger] a_to_p(a).satisfied_by(ex),
{}

proof fn tla_exists_unfold_ex<T, A>(ex: Execution<T>, a_to_p: spec_fn(A) -> TempPred<T>)
    requires tla_exists(a_to_p).satisfied_by(ex),
    ensures exists |a| #[trigger] a_to_p(a).satisfied_by(ex),
{}

proof fn tla_exists_intro_by_witness_ex<T, A>(ex: Execution<T>, a_to_p: spec_fn(A) -> TempPred<T>, witness_a: A)
    requires a_to_p(witness_a).satisfied_by(ex),
    ensures tla_exists(a_to_p).satisfied_by(ex)
{}

spec fn tla_exists_choose_witness_ex<T, A>(ex: Execution<T>, a_to_p: spec_fn(A) -> TempPred<T>) -> A
    recommends exists |a| #[trigger] a_to_p(a).satisfied_by(ex),
{
    let witness = choose |a| #[trigger] a_to_p(a).satisfied_by(ex);
    witness
}

proof fn implies_apply_ex<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.implies(q).satisfied_by(ex),
        p.satisfied_by(ex),
    ensures q.satisfied_by(ex),
{}

proof fn implies_apply_contrapositive_ex<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.implies(q).satisfied_by(ex),
        not(q).satisfied_by(ex),
    ensures not(p).satisfied_by(ex),
{}

proof fn implies_apply_with_always_ex<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.implies(q)).satisfied_by(ex),
        always(p).satisfied_by(ex),
    ensures always(q).satisfied_by(ex),
{
    always_unfold_ex::<T>(ex, p.implies(q));
    always_unfold_ex::<T>(ex, p);
}

proof fn entails_apply_ex<T>(ex: Execution<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.entails(q),
        p.satisfied_by(ex),
    ensures q.satisfied_by(ex),
{
    implies_apply_ex::<T>(ex, p, q);
}

proof fn not_eventually_by_always_not_ex<T>(ex: Execution<T>, p: TempPred<T>)
    requires always(not(p)).satisfied_by(ex),
    ensures not(eventually(p)).satisfied_by(ex),
{
    always_unfold_ex::<T>(ex, not(p));
}

proof fn always_propagate_forwards_ex<T>(ex: Execution<T>, p: TempPred<T>, i: nat)
    requires always(p).satisfied_by(ex),
    ensures always(p).satisfied_by(ex.suffix(i)),
{
    always_unfold_ex::<T>(ex, p);
    assert forall |j| p.satisfied_by(#[trigger] ex.suffix(i).suffix(j)) by {
        execution_equality::<T>(ex.suffix(i + j), ex.suffix(i).suffix(j));
    };
}

proof fn always_apply_ex<T>(ex: Execution<T>, p: TempPred<T>)
    requires always(p).satisfied_by(ex),
    ensures p.satisfied_by(ex),
{
    execution_equality::<T>(ex, ex.suffix(0));
}

proof fn eventually_propagate_backwards_ex<T>(ex: Execution<T>, p: TempPred<T>, i: nat)
    requires eventually(p).satisfied_by(ex.suffix(i)),
    ensures eventually(p).satisfied_by(ex),
{
    eventually_unfold_ex::<T>(ex.suffix(i), p);
    let witness_idx = eventually_choose_witness_ex(ex.suffix(i), p);
    execution_equality::<T>(ex.suffix(i).suffix(witness_idx), ex.suffix(i + witness_idx));
}

proof fn eventually_intro_by_witness_ex<T>(ex: Execution<T>, p: TempPred<T>, witness_idx: nat)
    requires p.satisfied_by(ex.suffix(witness_idx)),
    ensures eventually(p).satisfied_by(ex)
{}

spec fn eventually_choose_witness_ex<T>(ex: Execution<T>, p: TempPred<T>) -> nat
    recommends exists |i| p.satisfied_by(#[trigger] ex.suffix(i)),
{
    let witness = choose |i| p.satisfied_by(#[trigger] ex.suffix(i));
    witness
}

proof fn valid_p_implies_always_p<T>(p: TempPred<T>)
    requires valid(p),
    ensures valid(always(p)),
{
    assert forall |ex| #[trigger] always(p).satisfied_by(ex) by {
        assert(forall |i| #[trigger] p.satisfied_by(ex.suffix(i)));
    };
}

// TODO: name it as unpack_conditions_from_spec and rename that function
pub broadcast proof fn entails_implies<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires spec.and(p).entails(q),
    ensures #[trigger] spec.entails(p.implies(q)),
{
    assert forall |ex| spec.satisfied_by(ex) implies #[trigger] p.implies(q).satisfied_by(ex) by {
        if p.satisfied_by(ex) {
            entails_apply_ex::<T>(ex, spec.and(p), q);
        }
    };
}

// Prove p implies q vacuously
// pre:
//     spec |= q
// post:
//     spec |= p => q
pub broadcast proof fn vacuous_implies<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires spec.entails(q),
    ensures #[trigger] spec.entails(p.implies(q)),
{
    assert forall |ex| spec.satisfied_by(ex) implies #[trigger] p.implies(q).satisfied_by(ex) by {
        entails_apply_ex::<T>(ex, spec, q);
    };
}

// modus ponens
// pre:
//     spec |= p => q
//     spec |= p
// post:
//     spec |= q
pub proof fn implies_apply<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        spec.entails(p.implies(q)),
        spec.entails(p),
    ensures spec.entails(q),
{
    assert forall |ex| spec.satisfied_by(ex) implies #[trigger] q.satisfied_by(ex) by {
        implies_apply_ex::<T>(ex, spec, p);
        implies_apply_ex::<T>(ex, spec, p.implies(q));
        implies_apply_ex::<T>(ex, p, q);
    };
}

proof fn always_distributed_by_and<T>(p: TempPred<T>, q: TempPred<T>)
    ensures valid(always(p.and(q)).implies(always(p).and(always(q)))),
{
    assert forall |ex| #[trigger] always(p.and(q)).satisfied_by(ex) implies always(p).and(always(q)).satisfied_by(ex) by {
        always_unfold_ex::<T>(ex, p.and(q));
    };
}

proof fn init_invariant_rec_ex<T>(ex: Execution<T>, init: StatePred<T>, next: ActionPred<T>, inv: StatePred<T>, i: nat)
    requires
        init(ex.head()),
        forall |idx: nat| next(#[trigger] ex.suffix(idx).head(), ex.suffix(idx).head_next()),
        forall |idx: nat| init(#[trigger] ex.suffix(idx).head()) ==> inv(ex.suffix(idx).head()),
        forall |idx: nat| inv(#[trigger] ex.suffix(idx).head()) && next(ex.suffix(idx).head(), ex.suffix(idx).head_next()) ==> inv(ex.suffix(idx).head_next()),
    ensures inv(ex.suffix(i).head()),
    decreases i,
{
    if i == 0 {
        assert(init(ex.suffix(0).head()));
    } else {
        init_invariant_rec_ex::<T>(ex, init, next, inv, (i-1) as nat);
    }
}

proof fn always_p_or_eventually_q_rec_ex<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>, i: nat)
    requires
        forall |idx| p.satisfied_by(ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx)) ==> p.satisfied_by(ex.suffix(idx + 1)) || q.satisfied_by(ex.suffix(idx + 1)),
        forall |idx| next.satisfied_by(#[trigger] ex.suffix(idx)),
        forall |idx| !q.satisfied_by(#[trigger] ex.suffix(idx)),
        p.satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(i)),
    decreases i,
{
    if i == 0 {
        execution_equality::<T>(ex, ex.suffix(0));
    } else {
        always_p_or_eventually_q_rec_ex::<T>(ex, next, p, q, (i-1) as nat);
    }
}

proof fn always_p_or_eventually_q_ex<T>(ex: Execution<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        always(p.and(next).implies(later(p).or(later(q)))).satisfied_by(ex),
        always(next).satisfied_by(ex),
    ensures always(p.implies(always(p).or(eventually(q)))).satisfied_by(ex),
{
    assert forall |i| p.satisfied_by(#[trigger] ex.suffix(i)) implies
    always(p).satisfied_by(ex.suffix(i)) || eventually(q).satisfied_by(ex.suffix(i)) by {
        always_propagate_forwards_ex::<T>(ex, next, i);
        always_unfold_ex::<T>(ex.suffix(i), next);

        assert forall |idx| p.satisfied_by(#[trigger] ex.suffix(i).suffix(idx)) && next.satisfied_by(ex.suffix(i).suffix(idx))
        implies p.satisfied_by(ex.suffix(i).suffix(idx + 1)) || q.satisfied_by(ex.suffix(i).suffix(idx + 1)) by {
            always_propagate_forwards_ex::<T>(ex, p.and(next).implies(later(p).or(later(q))), i);
            always_propagate_forwards_ex::<T>(ex.suffix(i), p.and(next).implies(later(p).or(later(q))), idx);
            implies_apply_ex::<T>(ex.suffix(i).suffix(idx), p.and(next), later(p).or(later(q)));
            if later(p).satisfied_by(ex.suffix(i).suffix(idx)) {
                later_unfold_ex::<T>(ex.suffix(i).suffix(idx), p);
                execution_equality::<T>(ex.suffix(i).suffix(idx).suffix(1), ex.suffix(i).suffix(idx + 1));
            } else {
                later_unfold_ex::<T>(ex.suffix(i).suffix(idx), q);
                execution_equality::<T>(ex.suffix(i).suffix(idx).suffix(1), ex.suffix(i).suffix(idx + 1));
            }
        };

        if !eventually(q).satisfied_by(ex.suffix(i)) {
            not_eventually_unfold_ex::<T>(ex.suffix(i), q);
            assert forall |j| p.satisfied_by(#[trigger] ex.suffix(i).suffix(j)) by {
                always_p_or_eventually_q_rec_ex::<T>(ex.suffix(i), next, p, q, j);
            };
        }
    };
}

proof fn next_preserves_inv_rec_ex<T>(ex: Execution<T>, next: TempPred<T>, inv: TempPred<T>, i: nat)
    requires
        inv.satisfied_by(ex),
        forall |idx| next.satisfied_by(#[trigger] ex.suffix(idx)),
        forall |idx| inv.satisfied_by(#[trigger] ex.suffix(idx)) && next.satisfied_by(ex.suffix(idx))
            ==> inv.satisfied_by(ex.suffix(idx + 1)),
    ensures inv.satisfied_by(ex.suffix(i)),
    decreases i,
{
    if i == 0 {
        execution_equality::<T>(ex, ex.suffix(0));
    } else {
        next_preserves_inv_rec_ex::<T>(ex, next, inv, (i-1) as nat);
    }
}

proof fn instantiate_entailed_always_ex<T>(ex: Execution<T>, i: nat, spec: TempPred<T>, p: TempPred<T>)
    requires
        spec.satisfied_by(ex),
        spec.implies(always(p)).satisfied_by(ex),
    ensures p.satisfied_by(ex.suffix(i)),
{
    implies_apply_ex::<T>(ex, spec, always(p));
    always_unfold_ex::<T>(ex, p);
}

proof fn instantiate_entailed_leads_to_ex<T>(ex: Execution<T>, i: nat, spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        spec.satisfied_by(ex),
        spec.implies(p.leads_to(q)).satisfied_by(ex),
    ensures p.implies(eventually(q)).satisfied_by(ex.suffix(i)),
{
    implies_apply_ex::<T>(ex, spec, p.leads_to(q));
    leads_to_unfold_ex::<T>(ex, p, q);
}

// All the lemmas above are used internally for proving the lemmas below
// The following lemmas are used by developers to simplify liveness/safety proof

pub broadcast proof fn always_implies_to_leads_to<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires spec.entails(always(p.implies(q))),
    ensures #[trigger] spec.entails(p.leads_to(q)),
{
    assert forall |ex| spec.satisfied_by(ex)
    implies #[trigger] p.leads_to(q).satisfied_by(ex) by {
        implies_apply_ex(ex, spec, always(p.implies(q)));
        always_unfold_ex(ex, p.implies(q));
        assert forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i))
        implies eventually(q).satisfied_by(ex.suffix(i)) by {
            implies_apply_ex(ex.suffix(i), p, q);
            execution_equality::<T>(ex.suffix(i), ex.suffix(i).suffix(0));
        };
    };
}

pub proof fn execution_equality<T>(ex1: Execution<T>, ex2: Execution<T>)
    requires forall |i: nat| #[trigger] (ex1.nat_to_state)(i) == (ex2.nat_to_state)(i),
    ensures ex1 == ex2,
{
    assert(ex1.nat_to_state =~= ex2.nat_to_state);
    // fun_ext::<nat, T>(ex1.nat_to_state, ex2.nat_to_state);
}

pub proof fn temp_pred_equality<T>(p: TempPred<T>, q: TempPred<T>)
    requires
        p.entails(q),
        q.entails(p),
    ensures p == q,
{
    assert forall |ex: Execution<T>| #[trigger] (p.pred)(ex) == (q.pred)(ex) by {
        if (p.pred)(ex) {
            implies_apply_ex::<T>(ex, p, q);
        } else {
            implies_apply_contrapositive_ex::<T>(ex, q, p);
        }
    };
    assert(p.pred =~= q.pred);
    // fun_ext::<Execution<T>, bool>(p.pred, q.pred);
}

pub broadcast proof fn always_to_always_later<T>(spec: TempPred<T>, p: TempPred<T>)
    requires spec.entails(always(p)),
    ensures #[trigger] spec.entails(always(later(p))),
{
    assert forall |ex| #[trigger] always(p).satisfied_by(ex) implies always(later(p)).satisfied_by(ex) by {
        always_propagate_forwards_ex(ex, p, 1);
        assert forall |i| #[trigger] later(p).satisfied_by(ex.suffix(i)) by {
            execution_equality(ex.suffix(i).suffix(1), ex.suffix(1).suffix(i));
        }
    }
    entails_trans(spec, always(p), always(later(p)));
}

pub broadcast proof fn always_double_equality<T>(p: TempPred<T>)
    ensures #[trigger] always(always(p)) == always(p),
{
    assert forall |ex| #[trigger] always(p).satisfied_by(ex) implies always(always(p)).satisfied_by(ex) by {
        assert forall |i| #[trigger] always(p).satisfied_by(ex.suffix(i)) by {
            assert forall |j| #[trigger] p.satisfied_by(ex.suffix(i).suffix(j)) by {
                execution_equality(ex.suffix(i).suffix(j), ex.suffix(i + j));
                assert(p.satisfied_by(ex.suffix(i + j)));
            }
        }
    }
    assert forall |ex| #[trigger] always(always(p)).satisfied_by(ex) implies always(p).satisfied_by(ex) by {
        execution_equality(ex.suffix(0), ex);
        assert(always(p).satisfied_by(ex.suffix(0)));
    }
    temp_pred_equality::<T>(always(always(p)), always(p));
}

pub broadcast proof fn always_and_equality<T>(p: TempPred<T>, q: TempPred<T>)
    ensures #[trigger] always(p.and(q)) == always(p).and(always(q)),
{
    assert forall |ex| #[trigger] always(p.and(q)).satisfied_by(ex) implies always(p).and(always(q)).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) by {
            always_unfold_ex::<T>(ex, p.and(q));
        }
        assert(always(p).satisfied_by(ex));
        assert forall |i| #[trigger] q.satisfied_by(ex.suffix(i)) by {
            always_unfold_ex::<T>(ex, p.and(q));
        }
        assert(always(q).satisfied_by(ex));
    };
    temp_pred_equality::<T>(always(p.and(q)), always(p).and(always(q)));
}

#[macro_export]
macro_rules! always_and_equality_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::always_and_equality_n_internal!($($tail)*));
    };
}

#[macro_export]
macro_rules! always_and_equality_n_internal {
    ($p1:expr, $p2:expr) => {
        always_and_equality($p1, $p2);
    };
    ($p1:expr, $p2:expr, $($tail:tt)*) => {
        always_and_equality($p1, $p2);
        always_and_equality_n_internal!($p1.and($p2), $($tail)*);
    };
}

pub use always_and_equality_n;
pub use always_and_equality_n_internal;

proof fn p_and_always_p_equals_always_p<T>(p: TempPred<T>)
    ensures p.and(always(p)) == always(p),
{
    assert forall |ex| #[trigger] always(p).satisfied_by(ex) implies p.and(always(p)).satisfied_by(ex) by {
        always_apply_ex::<T>(ex, p);
    };
    temp_pred_equality::<T>(p.and(always(p)), always(p));
}

proof fn a_to_temp_pred_equality<T, A>(p: spec_fn(A) -> TempPred<T>, q: spec_fn(A) -> TempPred<T>)
    requires forall |a: A| #[trigger] p(a).entails(q(a)) && q(a).entails(p(a)),
    ensures p == q,
{
    assert forall |a: A| #[trigger] p(a) == q(a) by {
        temp_pred_equality::<T>(p(a), q(a));
    };
    assert(p =~= q);
    // fun_ext::<A, TempPred<T>>(p, q);
}

proof fn tla_exists_equality<T, A>(f: spec_fn(A, T) -> bool)
    ensures lift_state(|t| exists |a| #[trigger] f(a, t)) == tla_exists(|a| lift_state(|t| f(a, t))),
{
    let p = lift_state(|t| exists |a| #[trigger] f(a, t));
    let q = tla_exists(|a| lift_state(|t| f(a, t)));

    let partial_p = |t| exists |a| #[trigger] f(a, t);
    let partial_q = |a| lift_state(|t| f(a, t));
    assert forall |ex| p.satisfied_by(ex) implies q.satisfied_by(ex) by {
        assert(partial_p(ex.head()));
        assert(exists |a| #[trigger] f(a, ex.head()));
        let witness_a = choose |a| #[trigger] f(a, ex.head());
        assert(partial_q(witness_a).satisfied_by(ex));
    };

    temp_pred_equality::<T>(p, q);
}

// prove equality of tla_exists predicates with equality of closures
pub proof fn tla_exists_p_tla_exists_q_equality<T, A>(p: spec_fn(A) -> TempPred<T>, q: spec_fn(A) -> TempPred<T>)
    requires forall |a: A| #[trigger] p(a) == q(a),
    ensures tla_exists(p) == tla_exists(q),
{
    a_to_temp_pred_equality::<T, A>(p, q);
    temp_pred_equality::<T>(tla_exists(p), tla_exists(q));
}

pub proof fn tla_forall_p_tla_forall_q_equality<T, A>(p: spec_fn(A) -> TempPred<T>, q: spec_fn(A) -> TempPred<T>)
    requires forall |a: A| #[trigger] p(a) == q(a),
    ensures tla_forall(p) == tla_forall(q),
{
    a_to_temp_pred_equality::<T, A>(p, q);
    temp_pred_equality::<T>(tla_forall(p), tla_forall(q));
}

// Lift the "always" outside tla_forall if the function is previously wrapped by an "always"
// Note: Verus may not able to infer that (|a| func(a))(a) equals func(a).
//       Please turn to lemma tla_forall_always_equality_variant for troubleshooting.
pub proof fn tla_forall_always_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>)
    ensures tla_forall(|a: A| always(a_to_p(a))) == always(tla_forall(a_to_p)),
{
    let a_to_always_p = |a: A| always(a_to_p(a));

    assert forall |ex| #[trigger] tla_forall(a_to_always_p).satisfied_by(ex)
    implies always(tla_forall(a_to_p)).satisfied_by(ex) by {
        assert forall |i| #[trigger] tla_forall(a_to_p).satisfied_by(ex.suffix(i)) by {
            assert forall |a| #[trigger] a_to_p(a).satisfied_by(ex.suffix(i)) by {
                tla_forall_unfold_ex::<T, A>(ex, a_to_always_p);
                assert(a_to_always_p(a).satisfied_by(ex));
                always_unfold_ex::<T>(ex, a_to_p(a));
            };
        };
    };

    assert forall |ex| #[trigger] always(tla_forall(a_to_p)).satisfied_by(ex)
    implies tla_forall(a_to_always_p).satisfied_by(ex) by {
        assert forall |a| #[trigger] a_to_always_p(a).satisfied_by(ex) by {
            assert forall |i| #[trigger] a_to_p(a).satisfied_by(ex.suffix(i)) by {
                always_unfold_ex::<T>(ex, tla_forall(a_to_p));
                tla_forall_unfold_ex::<T, A>(ex.suffix(i), a_to_p);
            };
        };
    };

    temp_pred_equality::<T>(tla_forall(|a: A| always(a_to_p(a))), always(tla_forall(a_to_p)));
}

pub proof fn tla_forall_always_equality_variant<T, A>(a_to_always: spec_fn(A) -> TempPred<T>, a_to_p: spec_fn(A) -> TempPred<T>)
    requires forall |a: A| #![trigger a_to_always(a)] a_to_always(a).entails((|a: A| always(a_to_p(a)))(a)) && ((|a: A| always(a_to_p(a)))(a)).entails(a_to_always(a)),
    ensures tla_forall(a_to_always) == always(tla_forall(a_to_p)),
{
    a_to_temp_pred_equality::<T, A>(a_to_always, |a: A| always(a_to_p(a)));
    temp_pred_equality::<T>(tla_forall(a_to_always), tla_forall(|a: A| always(a_to_p(a))));
    tla_forall_always_equality::<T, A>(a_to_p);
}

proof fn tla_forall_not_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>)
    ensures tla_forall(|a: A| not(a_to_p(a))) == not(tla_exists(a_to_p)),
{
    let a_to_not_p = |a: A| not(a_to_p(a));
    assert forall |ex| #[trigger] tla_forall(a_to_not_p).satisfied_by(ex)
    implies not(tla_exists(a_to_p)).satisfied_by(ex) by {
        assert forall |a| !#[trigger] a_to_p(a).satisfied_by(ex) by {
            tla_forall_unfold_ex::<T, A>(ex, a_to_not_p);
            assert(a_to_not_p(a).satisfied_by(ex));
        };
    };

    temp_pred_equality::<T>(tla_forall(|a: A| not(a_to_p(a))), not(tla_exists(a_to_p)));
}

proof fn tla_forall_and_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures tla_forall(|a: A| a_to_p(a).and(q)) == tla_forall(a_to_p).and(q),
{
    let a_to_p_and_q = |a: A| a_to_p(a).and(q);
    assert forall |ex| #[trigger] tla_forall(a_to_p_and_q).satisfied_by(ex)
    implies (tla_forall(a_to_p).and(q)).satisfied_by(ex) by {
        tla_forall_unfold_ex::<T, A>(ex, a_to_p_and_q);
        // Now we unfold it to:
        // forall |a| a_to_p(a).and(q).satisfied_by(ex)
        // Use assert forall block to prove tla_forall(a_to_p).satisfied_by(ex)
        assert forall |a| #[trigger] a_to_p(a).satisfied_by(ex) by {
            assert(a_to_p_and_q(a).satisfied_by(ex));
        };
        // Use arbitrary() to instantiate the above forall to prove q.satisfied_by(ex)
        assert(a_to_p_and_q(arbitrary()).satisfied_by(ex));
    };

    temp_pred_equality::<T>(tla_forall(|a: A| a_to_p(a).and(q)), tla_forall(a_to_p).and(q));
}

pub proof fn tla_forall_apply<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, a: A)
    ensures tla_forall(a_to_p).entails(a_to_p(a)),
{
    assert forall |ex| #[trigger] tla_forall(a_to_p).satisfied_by(ex) implies a_to_p(a).satisfied_by(ex) by {
        tla_forall_unfold_ex::<T, A>(ex, a_to_p);
    }
}

// TODO: rename it to be use_always_tla_forall and add another always_tla_forall_apply
pub proof fn always_tla_forall_apply<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A) -> TempPred<T>, a: A)
    requires spec.entails(always(tla_forall(a_to_p))),
    ensures spec.entails(always(a_to_p(a))),
{
    entails_preserved_by_always(tla_forall(a_to_p), a_to_p(a));
    entails_trans(spec, always(tla_forall(a_to_p)), always(a_to_p(a)));
}

proof fn tla_forall_or_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures tla_forall(|a: A| a_to_p(a).or(q)) == tla_forall(a_to_p).or(q),
{
    let a_to_p_or_q = |a: A| a_to_p(a).or(q);
    assert forall |ex| #[trigger] tla_forall(a_to_p_or_q).satisfied_by(ex)
    implies (tla_forall(a_to_p).or(q)).satisfied_by(ex) by {
        tla_forall_unfold_ex::<T, A>(ex, a_to_p_or_q);
        if !q.satisfied_by(ex) {
            assert forall |a| #[trigger] a_to_p(a).satisfied_by(ex) by {
                assert(a_to_p_or_q(a).satisfied_by(ex));
            };
        }
    };

    temp_pred_equality::<T>(tla_forall(|a: A| a_to_p(a).or(q)), tla_forall(a_to_p).or(q));
}

// because Verus is bad at reasoning over closures,
// use tla_exists_p_tla_exists_q_equality if this doesn't help
pub broadcast proof fn tla_exists_and_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures tla_exists(|a: A| a_to_p(a).and(q)) == #[trigger] tla_exists(a_to_p).and(q),
{
    let a_to_p_and_q = |a: A| a_to_p(a).and(q);
    assert forall |ex| #[trigger] (tla_exists(a_to_p).and(q)).satisfied_by(ex)
    implies tla_exists(a_to_p_and_q).satisfied_by(ex) by {
        let witness_a = tla_exists_choose_witness_ex::<T, A>(ex, a_to_p);
        tla_exists_intro_by_witness_ex::<T, A>(ex, a_to_p_and_q, witness_a);
    };

    temp_pred_equality::<T>(tla_exists(|a: A| a_to_p(a).and(q)), tla_exists(a_to_p).and(q));
}

pub broadcast proof fn tla_exists_or_equality<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures tla_exists(|a: A| a_to_p(a).or(q)) == #[trigger] tla_exists(a_to_p).or(q),
{
    let a_to_p_or_q = |a: A| a_to_p(a).or(q);
    assert forall |ex| #[trigger] (tla_exists(a_to_p).or(q)).satisfied_by(ex)
    implies tla_exists(a_to_p_or_q).satisfied_by(ex) by {
        if !q.satisfied_by(ex) {
            let witness_a = tla_exists_choose_witness_ex::<T, A>(ex, a_to_p);
            tla_exists_intro_by_witness_ex::<T, A>(ex, a_to_p_or_q, witness_a);
        } else {
            assert(a_to_p_or_q(arbitrary()).satisfied_by(ex));
        }
    };

    temp_pred_equality::<T>(tla_exists(|a: A| a_to_p(a).or(q)), tla_exists(a_to_p).or(q));
}

proof fn tla_forall_implies_equality1<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures tla_forall(|a: A| a_to_p(a).implies(q)) == tla_exists(a_to_p).implies(q),
{
    let a_to_not_p = |a: A| not(a_to_p(a));
    a_to_temp_pred_equality::<T, A>(|a: A| a_to_p(a).implies(q), |a: A| a_to_not_p(a).or(q));
    temp_pred_equality::<T>(tla_forall(|a: A| a_to_p(a).implies(q)), tla_forall(|a: A| a_to_not_p(a).or(q)));
    tla_forall_or_equality::<T, A>(a_to_not_p, q);
    tla_forall_not_equality::<T, A>(a_to_p);
    temp_pred_equality::<T>(not(tla_exists(a_to_p)).or(q), tla_exists(a_to_p).implies(q));
}

proof fn tla_forall_implies_equality2<T, A>(p: TempPred<T>, a_to_q: spec_fn(A) -> TempPred<T>)
    ensures tla_forall(|a: A| p.implies(a_to_q(a))) == p.implies(tla_forall(a_to_q)),
{
    a_to_temp_pred_equality::<T, A>(|a: A| p.implies(a_to_q(a)), |a: A| a_to_q(a).or(not(p)));
    temp_pred_equality::<T>(tla_forall(|a: A| p.implies(a_to_q(a))), tla_forall(|a: A| a_to_q(a).or(not(p))));
    tla_forall_or_equality::<T, A>(a_to_q, not(p));
    temp_pred_equality::<T>(tla_forall(a_to_q).or(not(p)), p.implies(tla_forall(a_to_q)));
}

proof fn tla_exists_implies_equality1<T, A>(p: TempPred<T>, a_to_q: spec_fn(A) -> TempPred<T>)
    ensures tla_exists(|a: A| p.implies(a_to_q(a))) == p.implies(tla_exists(a_to_q)),
{
    a_to_temp_pred_equality::<T, A>(|a: A| p.implies(a_to_q(a)), |a: A| a_to_q(a).or(not(p)));
    temp_pred_equality::<T>(tla_exists(|a: A| p.implies(a_to_q(a))), tla_exists(|a: A| a_to_q(a).or(not(p))));
    tla_exists_or_equality::<T, A>(a_to_q, not(p));
    temp_pred_equality::<T>(tla_exists(a_to_q).or(not(p)), p.implies(tla_exists(a_to_q)));
}

proof fn tla_forall_leads_to_equality1<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    ensures tla_forall(|a: A| a_to_p(a).leads_to(q)) == tla_exists(a_to_p).leads_to(q),
{
    tla_forall_always_equality_variant::<T, A>(|a: A| a_to_p(a).leads_to(q), |a: A| a_to_p(a).implies(eventually(q)));
    tla_forall_implies_equality1::<T, A>(a_to_p, eventually(q));
}

proof fn tla_forall_always_implies_equality2<T, A>(p: TempPred<T>, a_to_q: spec_fn(A) -> TempPred<T>)
    ensures tla_forall(|a: A| always(p.implies(a_to_q(a)))) == always(p.implies(tla_forall(a_to_q))),
{
    tla_forall_always_equality_variant::<T, A>(|a: A| always(p.implies(a_to_q(a))), |a: A| p.implies(a_to_q(a)));
    tla_forall_implies_equality2::<T, A>(p, a_to_q);
}

// forall and always are commutative
pub broadcast proof fn spec_entails_always_tla_forall_equality<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A)->TempPred<T>)
    ensures
        #[trigger] spec.entails(always(tla_forall(a_to_p))) == (forall |a: A| spec.entails(always(#[trigger] a_to_p(a)))),
{
    if forall |a: A| spec.entails(always(#[trigger] a_to_p(a))) {
        spec_entails_always_tla_forall::<T, A>(spec, a_to_p);
    }
    if spec.entails(always(tla_forall(a_to_p))) {
        forall_spec_entails_always::<T, A>(spec, a_to_p);
    }
}

// push forall into always
proof fn spec_entails_always_tla_forall<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A)->TempPred<T>)
    requires forall |a: A| spec.entails(always(#[trigger] a_to_p(a))),
    ensures spec.entails(always(tla_forall(a_to_p))),
{
    let a_to_always = |a: A| always(a_to_p(a));
    spec_entails_tla_forall(spec, a_to_always);
    tla_forall_always_equality_variant::<T, A>(a_to_always, a_to_p);
}

// lift forall from within always
proof fn forall_spec_entails_always<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A)->TempPred<T>)
    requires spec.entails(always(tla_forall(a_to_p))),
    ensures forall |a: A| spec.entails(always(#[trigger] a_to_p(a))),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies forall |a: A| always(#[trigger] a_to_p(a)).satisfied_by(ex) by {
        entails_apply_ex::<T>(ex, spec, always(tla_forall(a_to_p)));
        always_unfold_ex::<T>(ex, tla_forall(a_to_p));
        assert forall |i: nat| (forall |a: A| #[trigger] a_to_p(a).satisfied_by(#[trigger] ex.suffix(i))) by {
            assert forall |a: A| #[trigger] a_to_p(a).satisfied_by(ex.suffix(i)) by {
                tla_forall_unfold_ex::<T, A>(ex.suffix(i), a_to_p);
            };
        }
    };
}

pub broadcast proof fn spec_entails_tla_forall<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A) -> TempPred<T>)
    requires forall |a: A| spec.entails(#[trigger] a_to_p(a)),
    ensures #[trigger] spec.entails(tla_forall(a_to_p)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies tla_forall(a_to_p).satisfied_by(ex) by {
        assert forall |a| #[trigger] a_to_p(a).satisfied_by(ex) by {
            implies_apply_ex::<T>(ex, spec, a_to_p(a));
        };
    };
}

pub broadcast proof fn always_implies_forall_intro<T, A>(spec: TempPred<T>, p: TempPred<T>, a_to_q: spec_fn(A) -> TempPred<T>)
    requires forall |a: A| #[trigger] spec.entails(always(p.implies(a_to_q(a)))),
    ensures #[trigger] spec.entails(always(p.implies(tla_forall(a_to_q)))),
{
    let a_to_always_p_implies_q = |a: A| always(p.implies(a_to_q(a)));
    spec_entails_tla_forall::<T, A>(spec, a_to_always_p_implies_q);
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies always(p.implies(tla_forall(a_to_q))).satisfied_by(ex) by {
        implies_apply_ex::<T>(ex, spec, tla_forall(a_to_always_p_implies_q));
        tla_forall_always_implies_equality2::<T, A>(p, a_to_q)
    };
}

// combines always leads to
// pre:
//     spec |= []p1 ~> []q1
//     spec |= []p2 ~> []q2
// post:
//     spec |= [](p1 /\ p2) ~> [](q1 /\ q2)
pub broadcast proof fn always_leads_to_always_and<T>(spec: TempPred<T>, p1: TempPred<T>, p2: TempPred<T>, q1: TempPred<T>, q2: TempPred<T>)
    requires
        spec.entails(always(p1).leads_to(always(q1))),
        spec.entails(always(p2).leads_to(always(q2))),
    ensures #[trigger] spec.entails(always((p1).and(p2)).leads_to(always(q1.and(q2)))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies always(p1.and(p2)).leads_to(always(q1.and(q2))).satisfied_by(ex) by {
        entails_apply_ex(ex, spec, always(p1).leads_to(always(q1)));
        entails_apply_ex(ex, spec, always(p2).leads_to(always(q2)));
        leads_to_unfold_ex(ex, always(p1), always(q1));
        leads_to_unfold_ex(ex, always(p2), always(q2));
        assert forall |i| #[trigger] always(p1.and(p2)).satisfied_by(ex.suffix(i)) implies eventually(always(q1).and(always(q2))).satisfied_by(ex.suffix(i)) by {
            always_unfold_ex(ex.suffix(i), p1.and(p2));
            let witness1 = eventually_choose_witness_ex(ex.suffix(i), always(q1));
            let witness2 = eventually_choose_witness_ex(ex.suffix(i), always(q2));
            if witness1 > witness2 {
                execution_equality(ex.suffix(i).suffix(witness1), ex.suffix(i).suffix(witness2).suffix((witness1 - witness2) as nat));
                always_propagate_forwards_ex(ex.suffix(i).suffix(witness2), q2, (witness1 - witness2) as nat);
                assert(always(q1).and(always(q2)).satisfied_by(ex.suffix(i).suffix(witness1)));
            } else {
                execution_equality(ex.suffix(i).suffix(witness2), ex.suffix(i).suffix(witness1).suffix((witness2 - witness1) as nat));
                always_propagate_forwards_ex(ex.suffix(i).suffix(witness1), q1, (witness2 - witness1) as nat);
                assert(always(q1).and(always(q2)).satisfied_by(ex.suffix(i).suffix(witness2)));
            }
        }
        always_and_equality(q1, q2);
    }
}

// leads to proved by witness
// pre:
//     forall |a| spec |= p(a) ~> q
// post:
//     spec |= (exists |a| p(a)) ~> q
pub broadcast proof fn leads_to_exists_intro<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>)
    requires forall |a: A| #[trigger] spec.entails(a_to_p(a).leads_to(q)),
    ensures #[trigger] spec.entails(tla_exists(a_to_p).leads_to(q)),
{
    let a_to_p_leads_to_q = |a: A| a_to_p(a).leads_to(q);
    spec_entails_tla_forall::<T, A>(spec, a_to_p_leads_to_q);
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies tla_exists(a_to_p).leads_to(q).satisfied_by(ex) by {
        implies_apply_ex::<T>(ex, spec, tla_forall(a_to_p_leads_to_q));
        tla_forall_leads_to_equality1::<T, A>(a_to_p, q);
    };
}

// leads to tla_exists proved by witness
// pre:
//     forall |a| spec |= p(a) ~> q(a)
// post:
//     spec |= (exists |a| p(a)) ~> (exists |a| q(a))
pub broadcast proof fn leads_to_exists_pointwise<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A) -> TempPred<T>, a_to_q: spec_fn(A) -> TempPred<T>)
    requires forall |a: A| #[trigger] spec.entails(a_to_p(a).leads_to(a_to_q(a))),
    ensures #[trigger] spec.entails(tla_exists(a_to_p).leads_to(tla_exists(a_to_q))),
{
    let a_to_p_leads_to_q = |a: A| a_to_p(a).leads_to(a_to_q(a));
    spec_entails_tla_forall::<T, A>(spec, a_to_p_leads_to_q);
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies tla_exists(a_to_p).leads_to(tla_exists(a_to_q)).satisfied_by(ex) by {
        assert forall |i: nat| #[trigger] tla_exists(a_to_p).satisfied_by(ex.suffix(i)) implies eventually(tla_exists(a_to_q)).satisfied_by(ex.suffix(i)) by {
            let witness_a = tla_exists_choose_witness_ex::<T, A>(ex.suffix(i), a_to_p);
            entails_apply_ex::<T>(ex, spec, a_to_p(witness_a).leads_to(a_to_q(witness_a)));
            leads_to_unfold_ex::<T>(ex, a_to_p(witness_a), a_to_q(witness_a));
            let witness_n = eventually_choose_witness_ex(ex.suffix(i), a_to_q(witness_a));
            tla_exists_intro_by_witness_ex::<T, A>(ex.suffix(i).suffix(witness_n), a_to_q, witness_a);
            eventually_intro_by_witness_ex::<T>(ex.suffix(i), tla_exists(a_to_q), witness_n);
        };
    };
}

// leads to proved by conditional witness
// pre:
//     forall |a| pre(a) ==> spec |= p(a) ~> q
//     forall |a| p(a) |= pre(a)
// post:
//     spec |= (exists |a| p(a)) ~> q
// proof body completed purely by Copilot given cheetsheets above
pub proof fn leads_to_exists_intro_with_witness_pred<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A) -> TempPred<T>, q: TempPred<T>, pre: spec_fn(A) -> bool)
    requires
        forall |a: A| #[trigger] pre(a) ==> spec.entails(a_to_p(a).leads_to(q)),
        forall |a: A| a_to_p(a).entails(lift_state(|t: T| #[trigger] pre(a))),
    ensures spec.entails(tla_exists(a_to_p).leads_to(q)),
{
    let a_to_p_leads_to_q = |a: A| a_to_p(a).leads_to(q);
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies tla_exists(a_to_p).leads_to(q).satisfied_by(ex) by {
        assert forall |i: nat| #[trigger] tla_exists(a_to_p).satisfied_by(ex.suffix(i)) implies eventually(q).satisfied_by(ex.suffix(i)) by {
            let witness_a = tla_exists_choose_witness_ex::<T, A>(ex.suffix(i), a_to_p);
            assert(pre(witness_a)) by {
                entails_apply_ex::<T>(ex.suffix(i), a_to_p(witness_a), lift_state(|t: T| pre(witness_a)));
                assert(lift_state(|t: T| pre(witness_a)).satisfied_by(ex.suffix(i)));
            };
            entails_apply_ex::<T>(ex, spec, a_to_p(witness_a).leads_to(q));
            leads_to_unfold_ex::<T>(ex, a_to_p(witness_a), q);
            let witness_n = eventually_choose_witness_ex(ex.suffix(i), q);
            eventually_intro_by_witness_ex::<T>(ex.suffix(i), q, witness_n);
        };
    };
}

// This lemmas instantiates tla_forall for a.
pub proof fn spec_entails_tla_forall_apply<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A) -> TempPred<T>, a: A)
    requires spec.entails(tla_forall(a_to_p)),
    ensures spec.entails(a_to_p(a)),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies (a_to_p(a)).satisfied_by(ex) by {
        entails_apply_ex(ex, spec, tla_forall(a_to_p));
        assert(spec.implies(tla_forall(a_to_p)).satisfied_by(ex));
    };
}

// Obviously p ~> p is valid
// post:
//     |= p ~> p
pub broadcast proof fn leads_to_self<T>(p: TempPred<T>)
    ensures valid(#[trigger] p.leads_to(p)),
{
    assert forall |ex| #[trigger] always(p.implies(eventually(p))).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(p).satisfied_by(ex.suffix(i)) by {
            execution_equality::<T>(ex.suffix(i), ex.suffix(i).suffix(0));
            eventually_intro_by_witness_ex::<T>(ex.suffix(i), p, 0);
        };
    };
}

// Entails p if entails always p
// pre:
//     spec |= []p
// post:
//     spec |= p
pub proof fn eliminate_always<T>(spec: TempPred<T>, p: TempPred<T>)
    requires spec.entails(always(p)),
    ensures spec.entails(p),
{
    assert forall |ex| spec.satisfied_by(ex) implies #[trigger] p.satisfied_by(ex) by {
        implies_apply_ex(ex, spec, always(p));
        execution_equality(ex, ex.suffix(0));
    }
}

pub proof fn leads_to_eliminate_always<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires spec.entails(p.leads_to(always(q))),
    ensures spec.entails(p.leads_to(q)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(q).satisfied_by(ex) by {
        implies_apply_ex(ex, spec, p.leads_to(always(q)));
        leads_to_unfold_ex(ex, p, always(q));
        assert forall |i: nat| p.satisfied_by(ex.suffix(i)) implies eventually(q).satisfied_by(#[trigger] ex.suffix(i)) by {
            implies_apply_ex(ex.suffix(i), p, eventually(always(q)));
            let witness = eventually_choose_witness_ex(ex.suffix(i), always(q));
            always_apply_ex(ex.suffix(i).suffix(witness), q);
            eventually_intro_by_witness_ex(ex.suffix(i), q, witness);
        };
    };
}

// Always p entails p
// post:
//     []p |= p
pub proof fn always_entails_current<T>(p: TempPred<T>)
    ensures always(p).entails(p),
{
    assert forall |ex| #[trigger] always(p).satisfied_by(ex) implies p.satisfied_by(ex) by {
        always_apply_ex::<T>(ex, p);
    };
}

// Entails p and q if entails each of them.
// post:
//     spec |= p && q <==> spec |= p && spec |= q
pub broadcast proof fn entails_and<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    ensures #[trigger] spec.entails(p.and(q)) <==> spec.entails(p) && spec.entails(q),
{
    if spec.entails(p) && spec.entails(q) {
        assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.and(q).satisfied_by(ex) by {
            implies_apply_ex::<T>(ex, spec, p);
            implies_apply_ex::<T>(ex, spec, q);
        };
    }
    if spec.entails(p.and(q)) {
        entails_trans::<T>(spec, p.and(q), q);
        entails_trans::<T>(spec, p.and(q), p);
    }
}

// Entails
// pre:
//     p1 |= p2
//     p2 |= p3
//      ...
//     pn-1 |= pn
// post:
//     p1 |= pn
//
// Usage: entails_trans_n!(p1, p2, p3, p4)
#[macro_export]
macro_rules! entails_trans_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::entails_trans_n_internal!($($tail)*));
    };
}

#[macro_export]
macro_rules! entails_trans_n_internal {
    ($p1:expr, $p2:expr, $p3:expr) => {
        entails_trans($p1, $p2, $p3);
    };
    ($p1:expr, $p2:expr, $p3:expr, $($tail:tt)*) => {
        entails_trans($p1, $p2, $p3);
        entails_trans_n_internal!($p1, $p3, $($tail)*);
    };
}

pub use entails_trans_n;
pub use entails_trans_n_internal;

// Entails the conjunction of all the p if entails each of them.
// pre:
//     spec |= p1
//     spec |= p2
//        ...
//     spec |= pn
// post:
//     spec |= p1 /\ p2 /\ ... /\ pn
//
// Usage: entails_and_n!(spec, p1, p2, p3, p4)
#[macro_export]
macro_rules! entails_and_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::entails_and_n_internal!($($tail)*));
    };
}

#[macro_export]
macro_rules! entails_and_n_internal {
    ($spec:expr, $p1:expr, $p2:expr) => {
        entails_and($spec, $p1, $p2);
    };
    ($spec:expr, $p1:expr, $p2:expr, $($tail:tt)*) => {
        entails_and($spec, $p1, $p2);
        entails_and_n_internal!($spec, $p1.and($p2), $($tail)*);
    };
}

pub use entails_and_n;
pub use entails_and_n_internal;

// Entails always the conjunction of all the p if entails each always p.
// pre:
//     spec |= []p1
//     spec |= []p2
//        ...
//     spec |= []pn
// post:
//     spec |= [](p1 /\ p2 /\ ... /\ pn)
//
// Usage: entails_always_and_n!(spec, p1, p2, p3, p4)
#[macro_export]
macro_rules! entails_always_and_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::entails_always_and_n_internal!($($tail)*));
    };
}

#[macro_export]
macro_rules! entails_always_and_n_internal {
    ($spec:expr, $p1:expr) => {};
    ($spec:expr, $p1:expr, $p2:expr) => {
        entails_and($spec, always($p1), always($p2));
        always_and_equality($p1, $p2);
    };
    ($spec:expr, $p1:expr, $p2:expr, $($tail:tt)*) => {
        entails_and($spec, always($p1), always($p2));
        always_and_equality($p1, $p2);
        entails_always_and_n_internal!($spec, $p1.and($p2), $($tail)*);
    };
}

pub use entails_always_and_n;
pub use entails_always_and_n_internal;

// Entails all invariants unpacked from their conjunction
// pre:
//     spec |= []inv
//     inv |= p1, p2, ..., pn
// post:
//     spec |= []p1, []p2, ..., []pn
// Usage: entails_always_unpack_n!(spec, inv, p1, p2, ..., pn)
#[macro_export]
macro_rules! entails_always_unpack_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::entails_always_unpack_n_internal!($($tail)*));
    };
}

#[macro_export]
macro_rules! entails_always_unpack_n_internal {
    ($spec:expr, $inv:expr) => {};
    ($spec:expr, $inv:expr, $p1:expr) => {
        entails_preserved_by_always($inv, $p1);
        entails_trans($spec, always($inv), always($p1));
    };
    ($spec:expr, $inv:expr, $p1:expr, $($tail:tt)*) => {
        entails_preserved_by_always($inv, $p1);
        entails_trans($spec, always($inv), always($p1));
        entails_always_unpack_n_internal!($spec, $inv, $($tail)*);
    };
}

pub use entails_always_unpack_n;
pub use entails_always_unpack_n_internal;

// Merge the next and other state predicates together into one action predicate.
// Usage:
// Given next, p1, p2, p3, ...,
// returns |s, s_prime| next(s, s_prime) && p1(s) && p2(s) && p3(s) && ...
//
// Note: Verus reports strange errors saying the returned closure is not a spec_fn
#[macro_export]
macro_rules! merge_into_next {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::merge_into_next_internal!($($tail)*))
    }
}

#[macro_export]
macro_rules! merge_into_next_internal {
    ($next:expr, $($expr:expr),* $(,)?) => {
        |s, s_prime| {
            $next(s, s_prime) &&
            $(
                $expr(s) &&
            )*
            true
        }
    };
}

pub use merge_into_next;
pub use merge_into_next_internal;

// Combine the temporal predicates together using and.
// Usage:
// Given next, p1, p2, p3, ...,
// returns next.and(p1).and(p2).and(p3)...
#[macro_export]
macro_rules! combine_with_next {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::combine_with_next_internal!($($tail)*))
    }
}

#[macro_export]
macro_rules! combine_with_next_internal {
    ($next:expr) => {
        $next
    };
    ($next:expr, $($expr:expr),* $(,)?) => {
        $next $(
            .and($expr)
        )*
    };
}

pub use combine_with_next;
pub use combine_with_next_internal;

// Strengthen next with arbitrary number of predicates.
// pre:
//     spec |= p1
//     spec |= p2
//        ...
//     spec |= pn
//     p1 /\ p2 /\ ... /\ pn ==> partial_spec
// post:
//     spec |= all
//
// Usage: combine_spec_entails_n!(spec, partial_spec, p1, p2, p3, p4)
#[macro_export]
macro_rules! combine_spec_entails_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::combine_spec_entails_n_internal!($($tail)*))
    }
}

#[macro_export]
macro_rules! combine_spec_entails_n_internal {
    ($spec:expr, $partial_spec:expr, $($tail:tt)*) => {
        assert_by(
            $spec.entails(combine_with_next!($($tail)*)),
            {
                entails_and_n!($spec, $($tail)*);
            }
        );
        entails_trans($spec, combine_with_next!($($tail)*), $partial_spec);
    };
}

pub use combine_spec_entails_n;
pub use combine_spec_entails_n_internal;

// Strengthen next with arbitrary number of predicates.
// pre:
//     spec |= []p1
//     spec |= []p2
//        ...
//     spec |= []pn
//     p1 /\ p2 /\ ... /\ pn ==> partial_spec
// post:
//     spec |= []all
//
// Usage: combine_spec_entails_always_n!(spec, partial_spec, p1, p2, p3, p4)
#[macro_export]
macro_rules! combine_spec_entails_always_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::combine_spec_entails_always_n_internal!($($tail)*))
    }
}

#[macro_export]
macro_rules! combine_spec_entails_always_n_internal {
    ($spec:expr, $partial_spec:expr, $($tail:tt)*) => {
        assert_by(
            valid($spec.implies(always(combine_with_next!($($tail)*)))),
            {
                entails_always_and_n!($spec, $($tail)*);
            }
        );
        entails_preserved_by_always(combine_with_next!($($tail)*), $partial_spec);
        entails_trans($spec, always(combine_with_next!($($tail)*)), always($partial_spec));
    };
}

pub use combine_spec_entails_always_n;
pub use combine_spec_entails_always_n_internal;

// Show that an spec entails the invariant by a group of action/state predicates which are also invariants entailed by spec.
// pre:
//     partial_spec |= inv
//     spec |= []p1
//     spec |= []p2
//         ...
//     spec |= []pn
//     p1 /\ p2 /\ ... /\ pn ==> partial_spec
// post:
//     spec |= []inv
//
// Usage: invariant_n!(spec, partial_spec, inv, p1, p2, ..., pn)
#[macro_export]
macro_rules! invariant_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::invariant_n_internal!($($tail)*))
    }
}

#[macro_export]
macro_rules! invariant_n_internal {
    ($spec:expr, $partial_spec:expr, $inv:expr, $($tail:tt)*) => {
        assert_by(
            valid($spec.implies(always(combine_with_next!($($tail)*)))),
            {
                entails_always_and_n!($spec, $($tail)*);
            }
        );
        entails_preserved_by_always(combine_with_next!($($tail)*), $partial_spec);
        entails_trans($spec, always(combine_with_next!($($tail)*)), always($partial_spec));
        entails_preserved_by_always($partial_spec, $inv);
        entails_trans($spec, always($partial_spec), always($inv));
    };
}

pub use invariant_n;
pub use invariant_n_internal;

// Combining two specs together entails p and q if each of them entails p, q respectively.
// pre:
//     spec1 |= p
//     spec2 |= q
// post:
//     spec1 /\ spec2 |= p /\ q
pub broadcast proof fn entails_and_across_specs<T>(spec1: TempPred<T>, spec2: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        spec1.entails(p),
        spec2.entails(q),
    ensures #[trigger] spec1.and(spec2).entails(p.and(q)),
{
    assert forall |ex| #[trigger] spec1.and(spec2).satisfied_by(ex) implies p.and(q).satisfied_by(ex) by {
        implies_apply_ex::<T>(ex, spec1, p);
        implies_apply_ex::<T>(ex, spec2, q);
    };
}

pub broadcast proof fn true_leads_to_eventually_always_equality<T>(spec: TempPred<T>, p: TempPred<T>)
    ensures
        #[trigger] spec.entails(true_pred().leads_to(always(p))) <==> spec.entails(eventually(always(p))),
{
    if spec.entails(true_pred().leads_to(always(p))) {
        assert forall |ex| #[trigger] spec.satisfied_by(ex) implies eventually(always(p)).satisfied_by(ex) by {
            entails_apply_ex(ex, spec, true_pred().leads_to(always(p)));
            leads_to_unfold_ex(ex, true_pred(), always(p));
            assert(true_pred().satisfied_by(ex.suffix(0)));
            execution_equality(ex, ex.suffix(0));
        }
    }
    if spec.entails(eventually(always(p))) {
        assert forall |ex| #[trigger] spec.satisfied_by(ex) implies true_pred().leads_to(always(p)).satisfied_by(ex) by {
            entails_apply_ex(ex, spec, eventually(always(p)));
            let witness = eventually_choose_witness_ex(ex, always(p));
            assert forall |i: nat| true_pred().satisfied_by(ex.suffix(i)) implies eventually(always(p)).satisfied_by(#[trigger] ex.suffix(i)) by {
                assert(true_pred().satisfied_by(ex.suffix(i)));
                if i < witness {
                    execution_equality(ex.suffix(i).suffix((witness - i) as nat), ex.suffix(witness));
                    eventually_intro_by_witness_ex(ex.suffix(i), always(p), (witness - i) as nat);
                } else {
                    execution_equality(ex.suffix(witness).suffix((i - witness) as nat), ex.suffix(i).suffix(0));
                    always_propagate_forwards_ex(ex.suffix(witness), p, (i - witness) as nat);
                    eventually_intro_by_witness_ex(ex.suffix(i), always(p), 0);
                }
            }
        }
    }
}

// False is stable.
// Not broadcast: Verus cannot call a zero-argument broadcast lemma directly (https://github.com/verus-lang/verus/issues/3364).
// post:
//     |= stable(false)
pub proof fn false_is_stable<T>()
    ensures valid(stable(false_pred::<T>())),
{
    assert forall |ex| #[trigger] false_pred::<T>().satisfied_by(ex) implies always(false_pred::<T>()).satisfied_by(ex) by {
        assert(false);
    }
}

// True is stable.
// Not broadcast: Verus cannot call a zero-argument broadcast lemma directly (https://github.com/verus-lang/verus/issues/3364).
// valid_p_is_stable covers it automatically.
// post:
//     |= stable(true)
pub proof fn true_is_stable<T>()
    ensures valid(stable(true_pred::<T>())),
{
    assert forall |ex| #[trigger] true_pred::<T>().satisfied_by(ex) implies always(true_pred::<T>()).satisfied_by(ex) by {
        assert(true);
    }
}

// An always predicate is stable.
// post:
//     |= stable(always(p))
pub broadcast proof fn always_p_is_stable<T>(p: TempPred<T>)
    ensures valid(#[trigger] stable(always(p))),
{
    assert forall |ex| #[trigger] always(p).satisfied_by(ex) implies always(always(p)).satisfied_by(ex) by {
        assert forall |i| #[trigger] always(p).satisfied_by(ex.suffix(i)) by {
            always_propagate_forwards_ex::<T>(ex, p, i);
        }
    }
}

// A leads-to predicate is stable.
// post:
//     |= stable(p ~> q)
pub broadcast proof fn leads_to_is_stable<T>(p: TempPred<T>, q: TempPred<T>)
    ensures
        valid(#[trigger] stable(p.leads_to(q))),
{
    always_p_is_stable(p.implies(eventually(q)));
}

// Forall a leads-to predicate p -> q(a) is stable.
// post:
//     |= stable(tla_forall(|a| p -> q(a)))
pub proof fn tla_forall_a_p_leads_to_q_a_is_stable<T, A>(p: TempPred<T>, a_to_q: spec_fn(A) -> TempPred<T>)
    ensures valid(stable(tla_forall(|a: A| p.leads_to(a_to_q(a))))),
{
    let target = tla_forall(|a: A| p.leads_to(a_to_q(a)));
    assert forall |a: A| #[trigger] valid(stable(p.leads_to(a_to_q(a)))) by {
        leads_to_is_stable(p, a_to_q(a));
    }
    assert forall |ex| (forall |a: A| #[trigger] valid(stable(p.leads_to(a_to_q(a))))) implies #[trigger] stable(target).satisfied_by(ex) by {
        assert forall |i| (forall |a: A| #[trigger] valid(stable(p.leads_to(a_to_q(a))))) && target.satisfied_by(ex)
            implies #[trigger] target.satisfied_by(ex.suffix(i)) by {
            assert forall |a: A| p.leads_to(a_to_q(a)).satisfied_by(ex) implies #[trigger] p.leads_to(a_to_q(a)).satisfied_by(ex.suffix(i)) by {
                assert(valid(stable(p.leads_to(a_to_q(a)))));
                assert(stable(p.leads_to(a_to_q(a))).satisfied_by(ex));
                if (p.leads_to(a_to_q(a)).satisfied_by(ex)) {
                    assert(p.leads_to(a_to_q(a)).satisfied_by(ex.suffix(i)));
                }
            }
        }
    }
}


// Forall a leads-to predicate p(a) -> q(a) is stable.
// post:
//     |= stable(tla_forall(|a| p(a) -> q(a)))
pub proof fn tla_forall_a_p_a_leads_to_q_a_is_stable<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, a_to_q: spec_fn(A) -> TempPred<T>)
    ensures valid(stable(tla_forall(|a: A| a_to_p(a).leads_to(a_to_q(a))))),
{
    let target = tla_forall(|a: A| a_to_p(a).leads_to(a_to_q(a)));
    assert forall |a: A| #[trigger] valid(stable(a_to_p(a).leads_to(a_to_q(a)))) by {
        leads_to_is_stable(a_to_p(a), a_to_q(a));
    }
    assert forall |ex| (forall |a: A| #[trigger] valid(stable(a_to_p(a).leads_to(a_to_q(a))))) implies #[trigger] stable(target).satisfied_by(ex) by {
        assert forall |i| (forall |a: A| #[trigger] valid(stable(a_to_p(a).leads_to(a_to_q(a))))) && target.satisfied_by(ex)
            implies #[trigger] target.satisfied_by(ex.suffix(i)) by {
            assert forall |a: A| a_to_p(a).leads_to(a_to_q(a)).satisfied_by(ex) implies #[trigger] a_to_p(a).leads_to(a_to_q(a)).satisfied_by(ex.suffix(i)) by {
                assert(valid(stable(a_to_p(a).leads_to(a_to_q(a)))));
                assert(stable(a_to_p(a).leads_to(a_to_q(a))).satisfied_by(ex));
                if (a_to_p(a).leads_to(a_to_q(a)).satisfied_by(ex)) {
                    assert(a_to_p(a).leads_to(a_to_q(a)).satisfied_by(ex.suffix(i)));
                }
            }
        }
    }
}

// p and q is stable if both p and q are stable.
// pre:
//     |= stable(p)
//     |= stable(q)
// post:
//     |= stable(p /\ q)
pub broadcast proof fn stable_and<T>(p: TempPred<T>, q: TempPred<T>)
    requires
        valid(stable(p)),
        valid(stable(q)),
    ensures valid(#[trigger] stable(p.and(q))),
{
    assert forall |ex| #[trigger] p.and(q).satisfied_by(ex) implies always(p.and(q)).satisfied_by(ex) by {
        stable_unfold_ex::<T>(ex, p);
        stable_unfold_ex::<T>(ex, q);
    }
}

// p is stable if it preserves from s to s_prime
// pre:
//     next(s, s_prime) && p(s) ==> p(s_prime)
// post:
//     |= stable(lift_state(p))
pub proof fn next_to_stable<T>(next: ActionPred<T>, p: StatePred<T>)
    requires
        forall |s, s_prime| #[trigger] next(s, s_prime) && p(s) ==> p(s_prime),
    ensures
        always(lift_action(next)).entails(stable(lift_state(p))),
{
    assert forall |ex| #[trigger] always(lift_action(next)).satisfied_by(ex) implies stable(lift_state(p)).satisfied_by(ex) by {
        if lift_state(p).satisfied_by(ex) {
            assert forall |i: nat| #[trigger] lift_state(p).satisfied_by(ex.suffix(i)) by {
                next_to_stable_rec_ex::<T>(ex, next, p, i);
            }
        }
    };
}

proof fn next_to_stable_rec_ex<T>(ex: Execution<T>, next: ActionPred<T>, p: StatePred<T>, i: nat)
    requires
        lift_state(p).satisfied_by(ex),
        forall |s, s_prime| #[trigger] next(s, s_prime) && p(s) ==> p(s_prime),
        always(lift_action(next)).satisfied_by(ex),
    ensures
        lift_state(p).satisfied_by(ex.suffix(i)),
    decreases i,
{
    if i > 0 {
        always_propagate_forwards_ex::<T>(ex, lift_action(next), (i - 1) as nat);
        always_unfold_ex::<T>(ex.suffix((i - 1) as nat), lift_action(next));
        next_to_stable_rec_ex::<T>(ex, next, p, (i - 1) as nat);
        assert(p(ex.suffix(i).head())) by {
            assert(lift_action(next).satisfied_by(ex.suffix((i - 1) as nat)));
            assert(next(ex.suffix((i - 1) as nat).head(), ex.suffix((i - 1) as nat).head_next()));
            assert(p(ex.suffix((i - 1) as nat).head()));
        }
    } else {
        execution_equality::<T>(ex, ex.suffix(0));
    }
}

// p == always(p) if p is stable
// pre:
//     |= stable(p)
// post:
//     p == []p

pub proof fn stable_to_always<T>(p: TempPred<T>)
    requires valid(stable(p)),
    ensures p == always(p),
{
    assert forall |ex| #[trigger] p.satisfied_by(ex) implies always(p).satisfied_by(ex) by {
        stable_unfold_ex::<T>(ex, p);
    };
    assert forall |ex| #[trigger] always(p).satisfied_by(ex) implies p.satisfied_by(ex) by {
        always_apply_ex::<T>(ex, p);
    };
    temp_pred_equality::<T>(p, always(p));
}

// The conjunction of all the p is stable if each p is stable.
// pre:
//     |= stable(p1)
//     |= stable(p2)
//      ...
//     |= stable(pn)
// post:
//     |= stable(p1 /\ p2 /\ ... /\ pn)
//
// Usage: stable_and_n!(p1, p2, p3, p4)
#[macro_export]
macro_rules! stable_and_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::stable_and_n_internal!($($tail)*));
    };
}

#[macro_export]
macro_rules! stable_and_n_internal {
    ($p1:expr, $p2:expr) => {
        stable_and($p1, $p2);
    };
    ($p1:expr, $p2:expr, $($tail:tt)*) => {
        stable_and($p1, $p2);
        stable_and_n_internal!($p1.and($p2), $($tail)*);
    };
}

pub use stable_and_n;
pub use stable_and_n_internal;

// The conjunction of all the p is stable if each p is stable.
// post:
//     |= stable(always(p1) /\ always(p2) /\ ... /\ always(pn))
//
// Usage: stable_and_always_n!(p1, p2, p3, p4)
#[macro_export]
macro_rules! stable_and_always_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::stable_and_always_n_internal!($($tail)*));
    };
}

#[macro_export]
macro_rules! stable_and_always_n_internal {
    ($p1:expr, $($tail:expr),*) => {
        always_p_is_stable($p1);
        $(always_p_is_stable($tail);)*
        stable_and_n!(always($p1), $(always($tail)),*);
    };
}

pub use stable_and_always_n;
pub use stable_and_always_n_internal;

// Unpack the conditions from the left to the right side of |=
// pre:
//     |= stable(spec)
//     spec /\ c |= p ~> q
// post:
//     spec |= p /\ c ~> q
pub proof fn unpack_conditions_from_spec<T>(spec: TempPred<T>, c: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        valid(stable(spec)),
        spec.and(c).entails(p.leads_to(q)),
    ensures spec.entails(p.and(c).leads_to(q)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.and(c).leads_to(q).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.and(c).satisfied_by(ex.suffix(i)) implies eventually(q).satisfied_by(ex.suffix(i)) by {
            stable_unfold_ex::<T>(ex, spec);
            implies_apply_ex::<T>(ex.suffix(i), spec.and(c), p.leads_to(q));
            leads_to_unfold_ex::<T>(ex.suffix(i), p, q);
            execution_equality::<T>(ex.suffix(i), ex.suffix(i).suffix(0));
            implies_apply_ex::<T>(ex.suffix(i), p, eventually(q));
        };
    };
}

// Pack the conditions from the right to the left side of |=
// pre:
//     spec |= p /\ c ~> q
// post:
//     spec /\ []c |= p ~> q
pub proof fn pack_conditions_to_spec<T>(spec: TempPred<T>, c: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires spec.entails(p.and(c).leads_to(q)),
    ensures spec.and(always(c)).entails(p.leads_to(q)),
{
    assert forall |ex| #[trigger] spec.and(always(c)).satisfied_by(ex) implies p.leads_to(q).satisfied_by(ex) by {
        implies_apply_ex(ex, spec, p.and(c).leads_to(q));
        leads_to_unfold_ex(ex, p.and(c), q);
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(q).satisfied_by(ex.suffix(i)) by {
            always_propagate_forwards_ex(ex, c, i);
            implies_apply_ex(ex.suffix(i), p.and(c), eventually(q));
        }
    }
}

// This lemma is used to make the predicate as concise as possible.
// Similar to the first-order logic where p equals p /\ q when p -> q is satisfied,
// we can reduce the size of predicate when some part of it implies the rest.
// pre:
//     p |= q
// post:
//     p == p /\ q
pub proof fn simplify_predicate<T>(p: TempPred<T>, q: TempPred<T>)
    requires p.entails(q),
    ensures p == p.and(q),
{
    assert forall |ex| #[trigger] p.satisfied_by(ex) implies p.and(q).satisfied_by(ex) by {
        entails_and::<T>(p, p, q);
        entails_apply_ex::<T>(ex, p, p.and(q));
    };
    temp_pred_equality::<T>(p, p.and(q));
}

// Prove safety by induction.
// pre:
//     |= init => inv
//     |= inv /\ next => inv'
//     spec |= init /\ []next
// post:
//     spec |= []inv
pub proof fn init_invariant<T>(spec: TempPred<T>, init: StatePred<T>, next: ActionPred<T>, inv: StatePred<T>)
    requires
        forall |s: T| #[trigger] init(s) ==> inv(s),
        forall |s, s_prime: T| inv(s) && #[trigger] next(s, s_prime) ==> inv(s_prime),
        spec.entails(lift_state(init)),
        spec.entails(always(lift_action(next))),
    ensures spec.entails(always(lift_state(inv))),
{
    assert forall |ex: Execution<T>| spec.satisfied_by(ex)
    implies #[trigger] always(lift_state(inv)).satisfied_by(ex) by {
        implies_apply_ex(ex, spec, lift_state(init));
        implies_apply_ex(ex, spec, always(lift_action(next)));
        always_unfold_ex::<T>(ex, lift_action(next));
        assert forall |i: nat| inv(#[trigger] ex.suffix(i).head()) by {
            init_invariant_rec_ex(ex, init, next, inv, i);
        };
    };
}

// Strengthen next with inv.
// pre:
//     spec |= []next
//     spec |= []inv
//     |= next /\ inv <=> next_and_inv
// post:
//     spec |= []next_and_inv
pub proof fn strengthen_next<T>(spec: TempPred<T>, next: ActionPred<T>, inv: StatePred<T>, next_and_inv: ActionPred<T>)
    requires
        spec.entails(always(lift_action(next))),
        spec.entails(always(lift_state(inv))),
        lift_action(next_and_inv).entails(lift_action(next).and(lift_state(inv))),
        lift_action(next).and(lift_state(inv)).entails(lift_action(next_and_inv)),
    ensures spec.entails(always(lift_action(next_and_inv))),
{
    entails_and::<T>(spec, always(lift_action(next)), always(lift_state(inv)));
    always_and_equality::<T>(lift_action(next), lift_state(inv));
    temp_pred_equality::<T>(lift_action(next_and_inv), lift_action(next).and(lift_state(inv)));
}

// Get the initial leads_to.
// pre:
//     spec |= [](p /\ next => p' \/ q')
//     spec |= [](p /\ next /\ forward => q')
//     spec |= []next
//     spec |= []p ~> forward
// post:
//     spec |= p ~> q
pub proof fn wf1_variant<T>(spec: TempPred<T>, next: TempPred<T>, forward: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        spec.entails(always(p.and(next).implies(later(p).or(later(q))))),
        spec.entails(always(p.and(next).and(forward).implies(later(q)))),
        spec.entails(always(next)),
        spec.entails(always(p).leads_to(forward)),
    ensures spec.entails(p.leads_to(q)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(q).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i))
        implies eventually(q).satisfied_by(ex.suffix(i)) by {
            implies_apply_ex::<T>(ex, spec, always(next));
            implies_apply_ex::<T>(ex, spec, always(p.and(next).implies(later(p).or(later(q)))));
            implies_apply_ex::<T>(ex, spec, always(p.and(next).and(forward).implies(later(q))));

            always_p_or_eventually_q_ex::<T>(ex, next, p, q);
            implies_apply_ex::<T>(ex.suffix(i), p, always(p).or(eventually(q)));
            if always(p).satisfied_by(ex.suffix(i)) {
                implies_apply_ex::<T>(ex, spec, always(p).leads_to(forward));
                leads_to_unfold_ex::<T>(ex, always(p), forward);
                implies_apply_ex::<T>(ex.suffix(i), always(p), eventually(forward));
                let witness_idx = eventually_choose_witness_ex::<T>(ex.suffix(i), forward);

                always_propagate_forwards_ex::<T>(ex, next, i);
                always_propagate_forwards_ex::<T>(ex, p.and(next).and(forward).implies(later(q)), i);
                implies_apply_ex::<T>(ex.suffix(i).suffix(witness_idx), p.and(next).and(forward), later(q));
                execution_equality::<T>(ex.suffix(i).suffix(witness_idx).suffix(1), ex.suffix(i).suffix(witness_idx + 1));

                eventually_intro_by_witness_ex::<T>(ex.suffix(i), q, witness_idx+1);
            }
        }
    }
}

// Get the initial leads_to with a stronger wf assumption than wf1_variant.
// pre:
//     |= p /\ next => p' \/ q'
//     |= p /\ next /\ forward => q'
//     |= p => enabled(forward)
//     spec |= []next
//     spec |= wf(forward)
// post:
//     spec |= p ~> q
pub proof fn wf1<T>(spec: TempPred<T>, next: ActionPred<T>, forward: ActionPred<T>, p: StatePred<T>, q: StatePred<T>)
    requires
        forall |s, s_prime: T| p(s) && #[trigger] next(s, s_prime) ==> p(s_prime) || q(s_prime),
        forall |s, s_prime: T| p(s) && #[trigger] next(s, s_prime) && forward(s, s_prime) ==> q(s_prime),
        forall |s: T| #[trigger] p(s) ==> enabled(forward)(s),
        spec.entails(always(lift_action(next))),
        spec.entails(weak_fairness(forward)),
    ensures spec.entails(lift_state(p).leads_to(lift_state(q))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies always(lift_state(p)).leads_to(lift_action(forward)).satisfied_by(ex) by {
        assert forall |i| #[trigger] always(lift_state(p)).satisfied_by(ex.suffix(i)) implies eventually(lift_action(forward)).satisfied_by(ex.suffix(i)) by {
            assert(always(lift_state(p).implies(lift_state(enabled(forward)))).satisfied_by(ex.suffix(i)));
            implies_apply_with_always_ex::<T>(ex.suffix(i), lift_state(p), lift_state(enabled(forward)));
            execution_equality::<T>(ex.suffix(i).suffix(0), ex.suffix(i));

            implies_apply_ex::<T>(ex, spec, weak_fairness(forward));
            weak_fairness_unfold_ex::<T>(ex, forward);
            implies_apply_ex::<T>(ex.suffix(i), lift_state(enabled(forward)), eventually(lift_action(forward)));
        };
    };
    wf1_variant::<T>(spec, lift_action(next), lift_action(forward), lift_state(p), lift_state(q));
}

// Connects two valid implies.
// pre:
//     p |= q
//     q |= r
// post:
//     p |= r
pub proof fn entails_trans<T>(p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires
        p.entails(q),
        q.entails(r),
    ensures p.entails(r),
{
    assert forall |ex| p.satisfied_by(ex) implies r.satisfied_by(ex) by {
        implies_apply_ex::<T>(ex, p, q);
        implies_apply_ex::<T>(ex, q, r);
    };
}

// If p implies q for all executions, p will leads to q anyway.
// pre:
//     p |= q
// post:
//     spec |= p ~> q
// Note: there is no constraint on spec, it can be true_pred().
pub broadcast proof fn entails_implies_leads_to<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires p.entails(q),
    ensures #[trigger] spec.entails(p.leads_to(q)),
{
    valid_p_implies_always_p(p.implies(q));
    always_implies_to_leads_to(spec, p, q);
}

pub broadcast proof fn entails_implies_eventually<T>(spec: TempPred<T>, p: TempPred<T>)
    requires spec.entails(p),
    ensures #[trigger] spec.entails(eventually(p)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies eventually(p).satisfied_by(ex) by {
        entails_apply_ex(ex, spec, p);
        execution_equality(ex, ex.suffix(0));
        eventually_intro_by_witness_ex(ex, p, 0);
    };
}

pub proof fn entails_exists_intro<T, A>(a_to_p: spec_fn(A) -> TempPred<T>, a_witness: A)
    ensures a_to_p(a_witness).entails(tla_exists(a_to_p)),
{
    assert forall |ex| a_to_p(a_witness).satisfied_by(ex) implies #[trigger] tla_exists(a_to_p).satisfied_by(ex) by {
        tla_exists_intro_by_witness_ex::<T, A>(ex, a_to_p, a_witness);
    };
}

// Introduce always to both sides of implies.
// pre:
//     p |= q
// post:
//     []p |= []q
pub broadcast proof fn entails_preserved_by_always<T>(p: TempPred<T>, q: TempPred<T>)
    requires p.entails(q),
    ensures #[trigger] always(p).entails(always(q)),
{
    assert forall |ex| always(p).satisfied_by(ex) implies always(q).satisfied_by(ex) by {
        assert forall |i:nat| q.satisfied_by(#[trigger] ex.suffix(i)) by {
            always_unfold_ex::<T>(ex, p);
            implies_apply_ex::<T>(ex.suffix(i), p, q);
        };
    };
}

// tla_exists(always(p(a))) if tla_exists(p(a)) and p(a) is preserved by next.
// pre:
//    spec |= exists |a| p(a)
//    spec |= []next
//    forall |s, s_prime| next(s, s_prime) && p(a)(s) ==> p(a)(s_prime)
// post:
//    spec |= exists |a| []p(a)
pub proof fn entails_exists_stable<T, A>(spec: TempPred<T>, next: ActionPred<T>, a_to_p: spec_fn(A) -> StatePred<T>)
    requires
        spec.entails(tla_exists(|a: A| lift_state(a_to_p(a)))),
        spec.entails(always(lift_action(next))),
        forall |s, s_prime| #![trigger next(s, s_prime)] forall |a| #[trigger] a_to_p(a)(s) && next(s, s_prime) ==> a_to_p(a)(s_prime),
    ensures
        spec.entails(tla_exists(|a: A| always(lift_state(a_to_p(a))))),
{
    assert forall |a| #[trigger] spec.entails(stable(lift_state(a_to_p(a)))) by {
        next_to_stable::<T>(next, a_to_p(a));
        entails_trans::<T>(spec, always(lift_action(next)), stable(lift_state(a_to_p(a))));
    };
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies tla_exists(|a: A| always(lift_state(a_to_p(a)))).satisfied_by(ex) by {
        entails_apply_ex::<T>(ex, spec, tla_exists(|a: A| lift_state(a_to_p(a))));
        let a_witness = tla_exists_choose_witness_ex::<T, A>(ex, |a: A| lift_state(a_to_p(a)));
        entails_apply_ex::<T>(ex, spec, stable(lift_state(a_to_p(a_witness))));
        stable_unfold_ex::<T>(ex, lift_state(a_to_p(a_witness)));
        tla_exists_intro_by_witness_ex::<T, A>(ex, |a: A| always(lift_state(a_to_p(a))), a_witness);
    };
}

// Weaken always by implies.
// pre:
//     |= p => q
//     spec |= []p
// post:
//     spec |= []q
pub proof fn always_weaken<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        p.entails(q),
        spec.entails(always(p)),
    ensures spec.entails(always(q)),
{
    entails_preserved_by_always::<T>(p, q);
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies always(q).satisfied_by(ex) by {
        implies_apply_ex::<T>(ex, spec, always(p));
        implies_apply_ex::<T>(ex, always(p), always(q));
    };
}

// Weaken an invariant by a state-level implication. Broadcast: it fires on a pair of invariants
// spec |= []p and spec |= []q that are both already terms.
// pre:
//     forall s. p(s) ==> q(s)
//     spec |= []p
// post:
//     spec |= []q
pub broadcast proof fn always_lift_state_weaken<T>(spec: TempPred<T>, p: StatePred<T>, q: StatePred<T>)
    requires
        forall |s: T| #[trigger] p(s) ==> q(s),
        spec.entails(always(lift_state(p))),
    ensures #![trigger spec.entails(always(lift_state(p))), spec.entails(always(lift_state(q)))] spec.entails(always(lift_state(q))),
{
    always_weaken(spec, lift_state(p), lift_state(q));
}

// Introduce always to both sides of always implies.
// pre:
//     spec |= [](p => q)
// post:
//     spec |= []([]p => []q)
pub broadcast proof fn always_implies_preserved_by_always<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires spec.entails(always(p.implies(q))),
    ensures #[trigger] spec.entails(always(always(p).implies(always(q)))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies always(always(p).implies(always(q))).satisfied_by(ex) by {
        assert forall |i| #[trigger] always(p).satisfied_by(ex.suffix(i)) implies always(q).satisfied_by(ex.suffix(i)) by {
            assert forall |j| #[trigger] q.satisfied_by(ex.suffix(i).suffix(j)) by {
                implies_apply_ex::<T>(ex, spec, always(p.implies(q)));
                always_unfold_ex::<T>(ex, p.implies(q));
                execution_equality::<T>(ex.suffix(i + j), ex.suffix(i).suffix(j));

                always_unfold_ex::<T>(ex.suffix(i), p);

                implies_apply_ex::<T>(ex.suffix(i).suffix(j), p, q);
            };
        };
    };
}

// Enhance the conclusion of leads to always using invariant.
// pre:
//     spec |= []inv
//     spec |= p ~> []q1
//     q1 /\ inv |= q2
// post:
//     spec |= p ~> []q2
pub proof fn leads_to_always_enhance<T>(spec: TempPred<T>, inv: TempPred<T>, p: TempPred<T>, q1: TempPred<T>, q2: TempPred<T>)
    requires
        spec.entails(always(inv)),
        spec.entails(p.leads_to(always(q1))),
        q1.and(inv).entails(q2),
    ensures spec.entails(p.leads_to(always(q2))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(always(q2)).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i))
        implies eventually(always(q2)).satisfied_by(ex.suffix(i)) by {
            implies_apply_ex(ex, spec, always(inv));
            implies_apply_ex(ex, spec, p.leads_to(always(q1)));
            leads_to_unfold_ex(ex, p, always(q1));
            implies_apply_ex(ex.suffix(i), p, eventually(always(q1)));
            let witness = eventually_choose_witness_ex(ex.suffix(i), always(q1));
            assert forall |j| #[trigger] q2.satisfied_by(ex.suffix(i).suffix(witness).suffix(j)) by {
                execution_equality(ex.suffix(i).suffix(witness).suffix(j), ex.suffix(i + witness + j));
                implies_apply_ex(ex.suffix(i).suffix(witness).suffix(j), q1.and(inv), q2);
            }
            eventually_intro_by_witness_ex(ex.suffix(i), always(q2), witness);
        }
    }
}

// Get eventually from leads_to.
// pre:
//     spec |= p
//     spec |= p ~> q
// post:
//     spec |= <>q
pub proof fn leads_to_apply<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        spec.entails(p),
        spec.entails(p.leads_to(q)),
    ensures spec.entails(eventually(q)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies eventually(q).satisfied_by(ex) by {
        implies_apply_ex::<T>(ex, spec, p);
        implies_apply_ex::<T>(ex, spec, p.leads_to(q));
        leads_to_unfold_ex::<T>(ex, p, q);
        execution_equality::<T>(ex, ex.suffix(0));
        implies_apply_ex::<T>(ex, p, eventually(q));
    };
}

// Connect two leads_to by transitivity.
// pre:
//     spec |= p ~> q
//     spec |= q ~> r
// post:
//     spec |= p ~> r
pub proof fn leads_to_trans<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires
        spec.entails(p.leads_to(q)),
        spec.entails(q.leads_to(r)),
    ensures spec.entails(p.leads_to(r)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex)
    implies p.leads_to(r).satisfied_by(ex) by {
        assert forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i))
        implies eventually(r).satisfied_by(ex.suffix(i)) by {
            entails_apply_ex(ex, spec, p.leads_to(q));
            always_unfold_ex(ex, p.implies(eventually(q)));
            implies_apply_ex(ex.suffix(i), p, eventually(q));
            eventually_unfold_ex(ex.suffix(i), q);
            let q_witness_idx = eventually_choose_witness_ex(ex.suffix(i), q);
            execution_equality::<T>(ex.suffix(i + q_witness_idx), ex.suffix(i).suffix(q_witness_idx));

            entails_apply_ex(ex, spec, q.leads_to(r));
            always_unfold_ex(ex, q.implies(eventually(r)));
            implies_apply_ex(ex.suffix(i + q_witness_idx), q, eventually(r));
            execution_equality::<T>(ex.suffix(i + q_witness_idx), ex.suffix(i).suffix(q_witness_idx));

            eventually_propagate_backwards_ex(ex.suffix(i), r, q_witness_idx);
        }
    };
}

#[macro_export]
macro_rules! leads_to_trans_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::leads_to_trans_n_internal!($($tail)*));
    };
}

#[macro_export]
macro_rules! leads_to_trans_n_internal {
    ($spec:expr, $p1:expr, $p2:expr, $p3:expr) => {
        leads_to_trans($spec, $p1, $p2, $p3);
    };
    ($spec:expr, $p1:expr, $p2:expr, $p3:expr, $($tail:tt)*) => {
        leads_to_trans($spec, $p1, $p2, $p3);
        leads_to_trans_n_internal!($spec, $p1, $p3, $($tail)*);
    };
}

pub use leads_to_trans_n;
pub use leads_to_trans_n_internal;

// Weaken leads_to by implies.
// pre:
//     spec |= [](p2 => p1)
//     spec |= [](q1 => q2)
//     spec |= p1 ~> q1
// post:
//     spec |= p2 ~> q2
pub proof fn leads_to_weaken<T>(spec: TempPred<T>, p1: TempPred<T>, q1: TempPred<T>, p2: TempPred<T>, q2: TempPred<T>)
    requires
        spec.entails(always(p2.implies(p1))),
        spec.entails(always(q1.implies(q2))),
        spec.entails(p1.leads_to(q1)),
    ensures spec.entails(p2.leads_to(q2)),
{
    always_implies_to_leads_to::<T>(spec, p2, p1);
    always_implies_to_leads_to::<T>(spec, q1, q2);
    leads_to_trans::<T>(spec, p2, p1, q1);
    leads_to_trans::<T>(spec, p2, q1, q2);
}

// Weaken leads_to by entails
// pre:
//     spec |= p1 ~> q
// post:
//     spec |= p1 /\ p2 ~> q
pub proof fn leads_to_weaken_premise<T>(spec: TempPred<T>, p1: TempPred<T>, p2: TempPred<T>, q: TempPred<T>)
    requires
        spec.entails(p1.leads_to(q)),
    ensures
        spec.entails(p1.and(p2).leads_to(q)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p1.and(p2).leads_to(q).satisfied_by(ex) by {
        entails_apply_ex::<T>(ex, spec, p1.leads_to(q));
        leads_to_unfold_ex::<T>(ex, p1, q);
        assert forall |i| #[trigger] p1.and(p2).satisfied_by(ex.suffix(i)) implies eventually(q).satisfied_by(ex.suffix(i)) by {
            entails_apply_ex::<T>(ex.suffix(i), p1.and(p2), p1);
        };
    };
}

// Combine leads_to with an entailed leads_to.
// pre:
//     spec |= p ~> q /\ r
//     q |= r ~> s
// post:
//     spec |= p ~> s
pub proof fn leads_to_trans_with_entailed_leads_to<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>, s: TempPred<T>)
    requires
        spec.entails(p.leads_to(q.and(r))),
        q.entails(r.leads_to(s)),
    ensures spec.entails(p.leads_to(s)),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies q.and(r).leads_to(s).satisfied_by(ex) by {
        assert forall |i: nat| #[trigger] q.and(r).satisfied_by(ex.suffix(i))
            implies eventually(s).satisfied_by(ex.suffix(i)) by {
            entails_apply_ex::<T>(ex.suffix(i), q, r.leads_to(s));
            leads_to_unfold_ex::<T>(ex.suffix(i), r, s);
            execution_equality::<T>(ex.suffix(i), ex.suffix(i).suffix(0));
            implies_apply_ex::<T>(ex.suffix(i), r, eventually(s));
        };
    };
    leads_to_trans::<T>(spec, p, q.and(r), s);
}

// Combine the premises of two leads_to using or.
// pre:
//     spec |= p ~> r
//     spec |= q ~> r
// post:
//     spec |= (p \/ q) ~> r
pub broadcast proof fn or_leads_to<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires
        spec.entails(p.leads_to(r)),
        spec.entails(q.leads_to(r)),
    ensures #[trigger] spec.entails(p.or(q).leads_to(r)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.or(q).leads_to(r).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.or(q).satisfied_by(ex.suffix(i)) implies eventually(r).satisfied_by(ex.suffix(i)) by {
            implies_apply_ex::<T>(ex, spec, p.leads_to(r));
            implies_apply_ex::<T>(ex, spec, q.leads_to(r));
            leads_to_unfold_ex::<T>(ex, p, r);
            leads_to_unfold_ex::<T>(ex, q, r);
        };
    };
}

// Combine the premises of all the leads_to using or.
// pre:
//     spec |= p1 ~> q
//     spec |= p2 ~> q
//         ...
//     spec |= pn ~> q
// post:
//     spec |= (p1 \/ p2 \/ ... \/ pn) ~> q
//
// Usage: or_leads_to_n!(spec, p1, p2, p3, p4; q)
#[macro_export]
macro_rules! or_leads_to_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::or_leads_to_n_internal!($($tail)*));
    };
}

#[macro_export]
macro_rules! or_leads_to_n_internal {
    ($spec:expr, $p1:expr, $p2:expr; $q:expr) => {
        or_leads_to($spec, $p1, $p2, $q);
    };
    ($spec:expr, $p1:expr, $p2:expr, $($rest:expr),+; $q:expr) => {
        or_leads_to($spec, $p1, $p2, $q);
        or_leads_to_n_internal!($spec, $p1.or($p2), $($rest),+; $q);
    };
}

pub use or_leads_to_n;
pub use or_leads_to_n_internal;

// result leads to q
// The 'result' is the equivalent temporal predicate of joining all following predicates with \/.
// pre:
//     result == p1 \/ p2 \/ ... \/ pn
//     spec |= p1 ~> q
//     spec |= p2 ~> q
//         ...
//     spec |= pn ~> q
// post:
//     spec |= result ~> q
//
// Usage: or_leads_to_combine_and_equality!(spec, result, p1, p2, p3; q)
#[macro_export]
macro_rules! or_leads_to_combine_and_equality {
    ($spec:expr, $result:expr, $p1:expr, $($rest:expr),+; $q:expr) => {
        temp_pred_equality(
            $result,
            $p1$(.or($rest))+
        );
        or_leads_to_n!($spec, $p1, $($rest),+; $q);
    }
}

pub use or_leads_to_combine_and_equality;

// Leads to the conjunction of all the []q if leads to each of them.
// pre:
//     spec |= p ~> []q1
//     spec |= p ~> []q2
//        ...
//     spec |= p ~> []qn
// post:
//     spec |= p ~> [](q1 /\ q2 /\ ... /\ qn)
//
// Usage: leads_to_always_and_n!(spec, p, q1, q2, q3, q4)
#[macro_export]
macro_rules! leads_to_always_and_n {
    [$($tail:tt)*] => {
        verus_proof_macro_exprs!($crate::rules::leads_to_always_and_n_internal!($($tail)*));
    };
}

#[macro_export]
macro_rules! leads_to_always_and_n_internal {
    ($spec:expr, $p:expr, $q1:expr, $q2:expr) => {
        leads_to_always_and($spec, $p, $q1, $q2);
    };
    ($spec:expr, $p:expr, $q1:expr, $q2:expr, $($tail:tt)*) => {
        leads_to_always_and($spec, $p, $q1, $q2);
        always_and_equality($q1, $q2);
        leads_to_always_and_n_internal!($spec, $p, $q1.and($q2), $($tail)*);
    };
}

pub use leads_to_always_and_n;
pub use leads_to_always_and_n_internal;

// Leads to []tla_forall(a_to_p) if forall a, it leads []a_to_p(a).
// pre:
//     forall |a: A|, spec |= p ~> []a_to_p(a)
//     forall |a: A|, a \in domain
//     domain.len() > 0
// post:
//     spec |= []tla_forall(a_to_p)
// The domain set assist in showing type A contains finite elements.
//
// This lemma is actually similar to leads_to_always_and_n when the n predicates are all a_to_p(a) for some a.
// This is because tla_forall(a_to_p) == a_to_p(a1).and(a_to_p(a2))....and(a_to_p(an)), We only consider the case when
pub proof fn leads_to_always_tla_forall<T, A>(spec: TempPred<T>, p: TempPred<T>, a_to_p: spec_fn(A)->TempPred<T>, domain: Set<A>)
    requires
        forall |a: A| spec.entails(p.leads_to(always(#[trigger] a_to_p(a)))),
        domain.len() > 0,
        forall |a: A| #[trigger] domain.contains(a),
    ensures spec.entails(p.leads_to(always(tla_forall(a_to_p)))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(always(tla_forall(a_to_p))).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(always(tla_forall(a_to_p))).satisfied_by(ex.suffix(i)) by {
            assert forall |a: A| p.leads_to(always(#[trigger] a_to_p(a))).satisfied_by(ex) by {
                implies_apply_ex::<T>(ex, spec, p.leads_to(always(a_to_p(a))));
            }
            assert forall |a: A| eventually(always(#[trigger] a_to_p(a))).satisfied_by(ex.suffix(i)) by {
                implies_apply_ex::<T>(ex.suffix(i), p, eventually(always(a_to_p(a))));
            }
            eventually_always_tla_forall_apply_ex::<T, A>(ex.suffix(i), a_to_p, domain);
        };
    };
}

// free p from leads_to_always_tla_forall, dual of eventually_always_tla_forall_unfold_ex
pub proof fn spec_entails_eventually_always_tla_forall<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A)->TempPred<T>, domain: Set<A>)
    requires
        forall |a: A| spec.entails(eventually(always(#[trigger] a_to_p(a)))),
        domain.len() > 0,
        forall |a: A| #[trigger] domain.contains(a),
    ensures spec.entails(eventually(always(tla_forall(a_to_p)))),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies eventually(always(tla_forall(a_to_p))).satisfied_by(ex) by {
        assert forall |a: A| eventually(always(#[trigger] a_to_p(a))).satisfied_by(ex) by {
            entails_apply_ex::<T>(ex, spec, eventually(always(a_to_p(a))));
        }
        eventually_always_tla_forall_apply_ex::<T, A>(ex, a_to_p, domain);
    };
}

proof fn eventually_always_tla_forall_apply_ex<T, A>(ex: Execution<T>, a_to_p: spec_fn(A)->TempPred<T>, domain: Set<A>)
    requires
        forall |a: A| eventually(always(#[trigger] a_to_p(a))).satisfied_by(ex),
        domain.len() > 0, // TODO: remove this and prove trivial case
        forall |a: A| #[trigger] domain.contains(a),
    ensures eventually(always(tla_forall(a_to_p))).satisfied_by(ex),
{
    let a_to_witness = Map::new(domain, |a: A| eventually_choose_witness_ex::<T>(ex, always(a_to_p(a))));
    let leq = |a1: nat, a2: nat| a1 <= a2;
    let values = a_to_witness.values();
    assert(a_to_witness.dom() =~= domain);
    assert(values.len() > 0) by {
        let x = a_to_witness.dom().choose();
        assert(values.contains(a_to_witness[x]));
    };
    let max_witness = values.find_unique_maximal(leq);
    values.find_unique_maximal_ensures(leq);
    values.lemma_maximal_equivalent_greatest(leq, max_witness);
    assert forall |a: A| always(#[trigger] a_to_p(a)).satisfied_by(ex.suffix(max_witness)) by {
        assert(values.has_greatest(leq, max_witness));
        let witness = a_to_witness[a];
        assert(leq(witness, max_witness));
        always_propagate_forwards_ex::<T>(ex.suffix(witness), a_to_p(a), (max_witness - witness) as nat);
        execution_equality::<T>(ex.suffix(max_witness), ex.suffix(witness).suffix((max_witness - witness) as nat));
    }
    eventually_intro_by_witness_ex(ex, always(tla_forall(a_to_p)), max_witness);
}

// domain maps state to a finite set
#[verifier(spinoff_prover)]
#[verifier::rlimit(30)]
pub proof fn spec_entails_eventually_always_within_dynamic_finite_domain<T, A>(
    spec: TempPred<T>, next: ActionPred<T>, a_to_p: spec_fn(A) -> StatePred<T>, domain: spec_fn(T) -> Set<A>
)
    requires
        spec.entails(always(lift_action(next))),
        // \A a in domain |= <>[] a_to_p(a)
        forall |a| spec.entails(lift_state(|s: T| domain(s).contains(a)).implies(eventually(always(lift_state(#[trigger] a_to_p(a)))))),
        // domain is non-increasing and preserving
        forall |s, s_prime| #[trigger] next(s, s_prime) ==> (forall |a| #[trigger] domain(s_prime).contains(a) ==> domain(s).contains(a)),
    ensures spec.entails(eventually(always(lift_state(|s: T| (forall |a| #[trigger] domain(s).contains(a) ==> a_to_p(a)(s)))))),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex)
        implies eventually(always(lift_state(|s| forall |a| #[trigger]domain(s).contains(a) ==> a_to_p(a)(s)))).satisfied_by(ex) by {
        entails_apply_ex::<T>(ex, spec, always(lift_action(next)));
        always_unfold_ex::<T>(ex, lift_action(next));
        // For each a in the initial domain, domain(ex.head())(a) holds, so we get eventually always a_to_p(a)
        let d0 = domain(ex.head());
        assert forall |a: A| #[trigger] d0.contains(a) implies eventually(always(lift_state(a_to_p(a)))).satisfied_by(ex) by {
            entails_apply_ex::<T>(ex, spec, lift_state(|s: T| domain(s).contains(a)).implies(eventually(always(lift_state(#[trigger] a_to_p(a))))));
            assert(lift_state(|s: T| domain(s).contains(a)).satisfied_by(ex));
            implies_apply_ex::<T>(ex, lift_state(|s: T| domain(s).contains(a)), eventually(always(lift_state(a_to_p(a)))));
        };
        if d0.len() > 0 {
            // Build a map from each a in d0 to its witness index
            let a_to_witness = Map::new(d0, |a: A| eventually_choose_witness_ex::<T>(ex, always(lift_state(a_to_p(a)))));
            let leq = |a1: nat, a2: nat| a1 <= a2;
            let values = a_to_witness.values();
            assert(a_to_witness.dom() =~= d0);
            assert(values.len() > 0) by {
                let x = a_to_witness.dom().choose();
                assert(d0.contains(x));
                assert(values.contains(a_to_witness[x]));
            };
            let max_witness = values.find_unique_maximal(leq);
            values.find_unique_maximal_ensures(leq);
            values.lemma_maximal_equivalent_greatest(leq, max_witness);
            // From max_witness onwards, for all a in d0, always(lift_state(a_to_p(a))) holds
            assert forall |a: A| d0.contains(a) implies always(lift_state(#[trigger] a_to_p(a))).satisfied_by(ex.suffix(max_witness)) by {
                assert(values.has_greatest(leq, max_witness));
                let witness = a_to_witness[a];
                assert(leq(witness, max_witness));
                always_propagate_forwards_ex::<T>(ex.suffix(witness), lift_state(a_to_p(a)), (max_witness - witness) as nat);
                execution_equality::<T>(ex.suffix(max_witness), ex.suffix(witness).suffix((max_witness - witness) as nat));
            }
            // from max_witness onwards, tla_forall(|a| lift_state(|s| domain(s,a) ==> a_to_p(a)(s))) holds
            assert forall |j: nat| lift_state(|s| forall |a| #[trigger] domain(s).contains(a) ==> a_to_p(a)(s)).satisfied_by(#[trigger] ex.suffix(max_witness).suffix(j)) by {
                assert forall |a: A| #![trigger a_to_p(a)] domain(ex.suffix(max_witness).suffix(j).head()).contains(a) implies a_to_p(a)(ex.suffix(max_witness).suffix(j).head()) by {
                    if d0.contains(a) {
                        // a_to_p(a) holds at this state since always(lift_state(a_to_p(a))) from max_witness
                        always_propagate_forwards_ex::<T>(ex.suffix(max_witness), lift_state(a_to_p(a)), j);
                        always_apply_ex::<T>(ex.suffix(max_witness).suffix(j), lift_state(a_to_p(a)));
                        assert(a_to_p(a)(ex.suffix(max_witness).suffix(j).head()));
                        // the implication domain(s).contains(a) ==> a_to_p(a)(s) holds because a_to_p(a)(s) is true
                    } else {
                        assert(!domain(ex.head()).contains(a));
                        let inv = lift_state(|s: T| !domain(s).contains(a));
                        assert(inv.satisfied_by(ex));
                        assert forall |idx: nat| inv.satisfied_by(#[trigger] ex.suffix(idx)) && lift_action(next).satisfied_by(ex.suffix(idx))
                            implies inv.satisfied_by(ex.suffix(idx + 1)) by {
                            execution_equality::<T>(ex.suffix(idx + 1), ex.suffix(idx).suffix(1));
                        };
                        next_preserves_inv_rec_ex::<T>(ex, lift_action(next), inv, (max_witness + j) as nat,);
                        assert(!domain(ex.suffix(max_witness + j).head()).contains(a));
                        execution_equality::<T>(ex.suffix(max_witness + j), ex.suffix(max_witness).suffix(j));
                    }
                }
            }
            eventually_intro_by_witness_ex(ex, always(lift_state(|s| forall |a| #[trigger] domain(s).contains(a) ==> a_to_p(a)(s))), max_witness);
        } else {
            assert forall |j: nat| lift_state(|s| forall |a| #[trigger] domain(s).contains(a) ==> a_to_p(a)(s)).satisfied_by(#[trigger] ex.suffix(j)) by {
                assert forall |a: A| #![trigger a_to_p(a)] domain(ex.suffix(j).head()).contains(a) implies a_to_p(a)(ex.suffix(j).head()) by {
                    // d0 is finite with len == 0, so prove !domain(ex.head())(a) by contradiction
                    if domain(ex.head()).contains(a) {
                        assert(d0.contains(a));
                        assert(false);
                    }
                    next_preserves_inv_rec_ex::<T>(ex, lift_action(next), lift_state(|s: T| !domain(s).contains(a)), j);
                };
            };
            execution_equality::<T>(ex, ex.suffix(0));
            eventually_intro_by_witness_ex(ex, always(lift_state(|s| forall |a| #[trigger] domain(s).contains(a) ==> a_to_p(a)(s))), 0);
        }
    };
}

// If p leads to each member of a family of state predicates over a domain always holding,
// then p leads to their conjunction always holding.
// The domain is a Set (hence finite): the proof takes the latest point from which some member always holds.
// For a family of temporal predicates over the whole type, see leads_to_always_tla_forall.
// pre:
//     forall a in domain. spec |= p ~> []a_to_q(a)
//     forall s. q(s) <==> (forall a in domain. a_to_q(a)(s))
// post:
//     spec |= p ~> []q
pub proof fn leads_to_always_lift_state_forall_within_domain<T, A>(
    spec: TempPred<T>, p: TempPred<T>, a_to_q: spec_fn(A) -> StatePred<T>, domain: Set<A>, q: StatePred<T>
)
    requires
        forall |a: A| #[trigger] domain.contains(a) ==> spec.entails(p.leads_to(always(lift_state(a_to_q(a))))),
        forall |s: T| #[trigger] q(s) <==> (forall |a: A| #[trigger] domain.contains(a) ==> a_to_q(a)(s)),
    ensures spec.entails(p.leads_to(always(lift_state(q)))),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies p.leads_to(always(lift_state(q))).satisfied_by(ex) by {
        assert forall |i: nat| p.satisfied_by(#[trigger] ex.suffix(i)) implies eventually(always(lift_state(q))).satisfied_by(ex.suffix(i)) by {
            if domain.len() == 0 {
                // vacuously true
                assert(forall |a: A| !domain.contains(a));
                assert(always(lift_state(q)).satisfied_by(ex.suffix(i).suffix(0))) by {
                    assert forall |j: nat| #[trigger] lift_state(q).satisfied_by(ex.suffix(i).suffix(0).suffix(j)) by {
                        assert(forall |a: A| !domain.contains(a));
                    }
                }
                eventually_intro_by_witness_ex::<T>(ex.suffix(i), always(lift_state(q)), 0);
            } else {
                assert forall |a: A| #[trigger] domain.contains(a) implies eventually(always(lift_state(a_to_q(a)))).satisfied_by(ex.suffix(i)) by {
                    entails_apply_ex::<T>(ex, spec, p.leads_to(always(lift_state(a_to_q(a)))));
                    leads_to_unfold_ex::<T>(ex, p, always(lift_state(a_to_q(a))));
                    implies_apply_ex::<T>(ex.suffix(i), p, eventually(always(lift_state(a_to_q(a)))));
                };
                let a_to_witness = Map::new(domain, |a: A| eventually_choose_witness_ex::<T>(ex.suffix(i), always(lift_state(a_to_q(a)))));
                let leq = |a1: nat, a2: nat| a1 <= a2;
                let values = a_to_witness.values();
                assert(a_to_witness.dom() =~= domain);
                assert(values.len() > 0) by {
                    let x = a_to_witness.dom().choose();
                    assert(domain.contains(x));
                    assert(values.contains(a_to_witness[x]));
                };
                let max_witness = values.find_unique_maximal(leq);
                values.find_unique_maximal_ensures(leq);
                values.lemma_maximal_equivalent_greatest(leq, max_witness);
                assert(always(lift_state(q)).satisfied_by(ex.suffix(i).suffix(max_witness))) by {
                    assert(values.has_greatest(leq, max_witness));
                    assert forall |a: A| #[trigger] domain.contains(a) implies always(lift_state(a_to_q(a))).satisfied_by(ex.suffix(i).suffix(max_witness)) by {
                        let witness = a_to_witness[a];
                        assert(leq(witness, max_witness));
                        always_propagate_forwards_ex::<T>(ex.suffix(i).suffix(witness), lift_state(a_to_q(a)), (max_witness - witness) as nat);
                        execution_equality::<T>(ex.suffix(i).suffix(max_witness), ex.suffix(i).suffix(witness).suffix((max_witness - witness) as nat));
                    }
                    assert forall |j: nat| #[trigger] lift_state(q).satisfied_by(ex.suffix(i).suffix(max_witness).suffix(j)) by {
                        assert forall |a: A| #[trigger] domain.contains(a) implies lift_state(a_to_q(a)).satisfied_by(ex.suffix(i).suffix(max_witness).suffix(j)) by {
                            always_propagate_forwards_ex::<T>(ex.suffix(i).suffix(max_witness), lift_state(a_to_q(a)), j);
                        }
                    }
                }
                eventually_intro_by_witness_ex::<T>(ex.suffix(i), always(lift_state(q)), max_witness);
            }
        }
    }
}

// If each member of a family of state predicates over a domain always holding leads to
// the corresponding member of another family always holding, then the same holds for their conjunctions.
// pre:
//     forall a in domain. spec |= []a_to_p(a) ~> []a_to_q(a)
//     forall s. p(s) <==> (forall a in domain. a_to_p(a)(s))
//     forall s. q(s) <==> (forall a in domain. a_to_q(a)(s))
// post:
//     spec |= []p ~> []q
pub proof fn leads_to_always_lift_state_forall_pointwise_within_domain<T, A>(
    spec: TempPred<T>, a_to_p: spec_fn(A) -> StatePred<T>, a_to_q: spec_fn(A) -> StatePred<T>, domain: Set<A>, p: StatePred<T>, q: StatePred<T>
)
    requires
        forall |a: A| #[trigger] domain.contains(a) ==> spec.entails(always(lift_state(a_to_p(a))).leads_to(always(lift_state(a_to_q(a))))),
        forall |s: T| #[trigger] p(s) <==> (forall |a: A| #[trigger] domain.contains(a) ==> a_to_p(a)(s)),
        forall |s: T| #[trigger] q(s) <==> (forall |a: A| #[trigger] domain.contains(a) ==> a_to_q(a)(s)),
    ensures spec.entails(always(lift_state(p)).leads_to(always(lift_state(q)))),
{
    assert forall |a: A| #[trigger] domain.contains(a) implies spec.entails(always(lift_state(p)).leads_to(always(lift_state(a_to_q(a))))) by {
        entails_preserved_by_always(lift_state(p), lift_state(a_to_p(a)));
        valid_p_implies_always_p(always(lift_state(p)).implies(always(lift_state(a_to_p(a)))));
        valid_p_implies_always_p(always(lift_state(a_to_q(a))).implies(always(lift_state(a_to_q(a)))));
        leads_to_weaken(spec, always(lift_state(a_to_p(a))), always(lift_state(a_to_q(a))), always(lift_state(p)), always(lift_state(a_to_q(a))));
    }
    leads_to_always_lift_state_forall_within_domain(spec, always(lift_state(p)), a_to_q, domain, q);
}

// dual of leads_to_always_tla_forall
// pre:
//     spec |= p ~> []tla_forall(a_to_p)
// post:
//     forall |a: A|, spec |= p ~> []a_to_p(a)
pub proof fn forall_leads_to_always<T, A>(spec: TempPred<T>, p: TempPred<T>, a_to_p: spec_fn(A)->TempPred<T>)
    requires spec.entails(p.leads_to(always(tla_forall(a_to_p)))),
    ensures forall |a: A| spec.entails(p.leads_to(always(#[trigger] a_to_p(a)))),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies forall |a: A| p.leads_to(always(#[trigger] a_to_p(a))).satisfied_by(ex) by {
        entails_apply_ex::<T>(ex, spec, p.leads_to(always(tla_forall(a_to_p))));
        assert forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i)) implies forall |a: A| eventually(always(#[trigger] a_to_p(a))).satisfied_by(ex.suffix(i)) by {
            leads_to_unfold_ex::<T>(ex, p, always(tla_forall(a_to_p)));
            // similar to always_tla_forall_unfold_ex, but on ex level
            let j = eventually_choose_witness_ex::<T>(ex.suffix(i), always(tla_forall(a_to_p)));
            always_unfold_ex::<T>(ex.suffix(i).suffix(j), tla_forall(a_to_p));
            assert forall |a: A| eventually(always(#[trigger] a_to_p(a))).satisfied_by(ex.suffix(i)) by {
                eventually_intro_by_witness_ex::<T>(ex.suffix(i), always(a_to_p(a)), j);
            };
        };
    };
}

// lift forall from eventually always
// pre:
//     spec |= <>[]tla_forall(a_to_p)
// post:
//     forall |a: A|, spec |= <>[]a_to_p(a)
pub proof fn eventually_always_tla_forall_unfold_ex<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A)->TempPred<T>)
    requires spec.entails(eventually(always(tla_forall(a_to_p)))),
    ensures forall |a: A| spec.entails(eventually(always(#[trigger] a_to_p(a)))),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies forall |a: A| eventually(always(#[trigger] a_to_p(a))).satisfied_by(ex) by {
        entails_apply_ex::<T>(ex, spec, eventually(always(tla_forall(a_to_p))));
        eventually_unfold_ex::<T>(ex, always(tla_forall(a_to_p)));
        let j = eventually_choose_witness_ex::<T>(ex, always(tla_forall(a_to_p)));
        always_unfold_ex::<T>(ex.suffix(j), tla_forall(a_to_p));
        assert forall |k: nat| forall |a: A| #[trigger] a_to_p(a).satisfied_by(#[trigger] ex.suffix(j).suffix(k)) by {
            tla_forall_unfold_ex::<T, A>(ex.suffix(j).suffix(k), a_to_p);
        };
        assert forall |a: A| eventually(always(#[trigger] a_to_p(a))).satisfied_by(ex) by {
            eventually_intro_by_witness_ex::<T>(ex, always(a_to_p(a)), j);
        };
    };
}

// Combine the conclusions of two eventually always
// pre:
//     spec |= <>[]p
//     spec |= <>[]q
//     p /\ q |= r
// post:
//     spec |= <>[](r)
pub proof fn eventually_always_and<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires
        spec.entails(eventually(always(p))),
        spec.entails(eventually(always(q))),
        p.and(q).entails(r),
    ensures spec.entails(eventually(always(r))),
{
    always_and_equality(p, q);
    entails_preserved_by_always(p.and(q), r);
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies eventually(always(r)).satisfied_by(ex) by {
        entails_apply_ex::<T>(ex, spec, eventually(always(p)));
        entails_apply_ex::<T>(ex, spec, eventually(always(q)));
        let witness_p_idx = eventually_choose_witness_ex::<T>(ex, always(p));
        let witness_q_idx = eventually_choose_witness_ex::<T>(ex, always(q));

        if witness_p_idx < witness_q_idx {
            always_propagate_forwards_ex::<T>(ex.suffix(witness_p_idx), p, (witness_q_idx - witness_p_idx) as nat);
            execution_equality::<T>(ex.suffix(witness_q_idx), ex.suffix(witness_p_idx).suffix((witness_q_idx - witness_p_idx) as nat));
            eventually_intro_by_witness_ex::<T>(ex, always(p).and(always(q)), witness_q_idx);
            entails_apply_ex::<T>(ex.suffix(witness_q_idx), always(p.and(q)), always(r));
            eventually_intro_by_witness_ex::<T>(ex, always(r), witness_q_idx);
        } else {
            always_propagate_forwards_ex::<T>(ex.suffix(witness_q_idx), q, (witness_p_idx - witness_q_idx) as nat);
            execution_equality::<T>(ex.suffix(witness_p_idx), ex.suffix(witness_q_idx).suffix((witness_p_idx - witness_q_idx) as nat));
            eventually_intro_by_witness_ex::<T>(ex, always(p).and(always(q)), witness_p_idx);
            entails_apply_ex::<T>(ex.suffix(witness_p_idx), always(p.and(q)), always(r));
            eventually_intro_by_witness_ex::<T>(ex, always(r), witness_p_idx);
        }
    };
}

// Combine the conclusions of two leads_to if the conclusions are stable.
// pre:
//     spec |= p ~> []q
//     spec |= p ~> []r
// If spec always satisfies q, then p leads to always q for any p.
pub broadcast proof fn always_entails_leads_to_always<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires spec.entails(always(q)),
    ensures #[trigger] spec.entails(p.leads_to(always(q))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(always(q)).satisfied_by(ex) by {
        entails_apply_ex::<T>(ex, spec, always(q));
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(always(q)).satisfied_by(ex.suffix(i)) by {
            always_propagate_forwards_ex(ex, q, i);
            execution_equality::<T>(ex.suffix(i).suffix(0), ex.suffix(i));
            eventually_intro_by_witness_ex::<T>(ex.suffix(i), always(q), 0);
        }
    }
}

// post:
//     spec |= p ~> [](q /\ r)
pub broadcast proof fn leads_to_always_and<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires
        spec.entails(p.leads_to(always(q))),
        spec.entails(p.leads_to(always(r))),
    ensures
        #[trigger] spec.entails(p.leads_to(always(q.and(r)))),
        spec.entails(p.leads_to(always(q).and(always(r)))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(always(q.and(r))).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(always(q.and(r))).satisfied_by(ex.suffix(i)) by {
            implies_apply_ex::<T>(ex, spec, p.leads_to(always(q)));
            implies_apply_ex::<T>(ex, spec, p.leads_to(always(r)));

            implies_apply_ex::<T>(ex.suffix(i), p, eventually(always(q)));
            implies_apply_ex::<T>(ex.suffix(i), p, eventually(always(r)));

            let witness_q_idx = eventually_choose_witness_ex::<T>(ex.suffix(i), always(q));
            let witness_r_idx = eventually_choose_witness_ex::<T>(ex.suffix(i), always(r));

            if witness_q_idx < witness_r_idx {
                always_propagate_forwards_ex::<T>(ex.suffix(i).suffix(witness_q_idx), q, (witness_r_idx - witness_q_idx) as nat);
                execution_equality::<T>(ex.suffix(i).suffix(witness_r_idx), ex.suffix(i).suffix(witness_q_idx).suffix((witness_r_idx - witness_q_idx) as nat));
                eventually_intro_by_witness_ex(ex.suffix(i), always(q.and(r)), witness_r_idx);
            } else {
                always_propagate_forwards_ex::<T>(ex.suffix(i).suffix(witness_r_idx), r, (witness_q_idx - witness_r_idx) as nat);
                execution_equality::<T>(ex.suffix(i).suffix(witness_q_idx), ex.suffix(i).suffix(witness_r_idx).suffix((witness_q_idx - witness_r_idx) as nat));
                eventually_intro_by_witness_ex(ex.suffix(i), always(q.and(r)), witness_q_idx);
            }
        };
    };
    always_and_equality(q, r);
}

// Combine the conclusions of two leads_to if the conclusions are stable.
// pre:
//     |= stable(q)
//     |= stable(r)
//     spec |= p ~> q
//     spec |= p ~> r
// post:
//     spec |= p ~> q /\ r
pub broadcast proof fn leads_to_stable_and<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires
        valid(stable(q)),
        valid(stable(r)),
        spec.entails(p.leads_to(q)),
        spec.entails(p.leads_to(r)),
    ensures #[trigger] spec.entails(p.leads_to(q.and(r))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(q.and(r)).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(q.and(r)).satisfied_by(ex.suffix(i)) by {
            implies_apply_ex::<T>(ex, spec, p.leads_to(q));
            implies_apply_ex::<T>(ex, spec, p.leads_to(r));
            leads_to_unfold_ex::<T>(ex, p, q);
            leads_to_unfold_ex::<T>(ex, p, r);
            implies_apply_ex::<T>(ex.suffix(i), p, eventually(q));
            implies_apply_ex::<T>(ex.suffix(i), p, eventually(r));
            let witness_q_idx = eventually_choose_witness_ex::<T>(ex.suffix(i), q);
            let witness_r_idx = eventually_choose_witness_ex::<T>(ex.suffix(i), r);
            stable_unfold_ex::<T>(ex.suffix(i).suffix(witness_q_idx), q);
            stable_unfold_ex::<T>(ex.suffix(i).suffix(witness_r_idx), r);
            if witness_q_idx < witness_r_idx {
                let d = (witness_r_idx - witness_q_idx) as nat;
                assert(q.satisfied_by(ex.suffix(i).suffix(witness_q_idx).suffix(d)));
                execution_equality::<T>(ex.suffix(i).suffix(witness_r_idx), ex.suffix(i).suffix(witness_q_idx).suffix(d));
                eventually_intro_by_witness_ex::<T>(ex.suffix(i), q.and(r), witness_r_idx);
            } else {
                let d = (witness_q_idx - witness_r_idx) as nat;
                assert(r.satisfied_by(ex.suffix(i).suffix(witness_r_idx).suffix(d)));
                execution_equality::<T>(ex.suffix(i).suffix(witness_q_idx), ex.suffix(i).suffix(witness_r_idx).suffix(d));
                eventually_intro_by_witness_ex::<T>(ex.suffix(i), q.and(r), witness_q_idx);
            }
        };
    };
}

// Combine the conclusions of two leads_to if the conclusions are stable.
// pre:
//     spec |= p ~> \E []q
//     spec |= p ~> []r
// post:
//     spec |= p ~> \E [](q /\ r)
//     spec |= p ~> \E []q /\ []r
pub proof fn leads_to_exists_always_and<T, A>(spec: TempPred<T>, p: TempPred<T>, a_to_q: spec_fn(A) -> TempPred<T>, r: TempPred<T>)
    requires
        spec.entails(p.leads_to(tla_exists(|a: A| always(a_to_q(a))))),
        spec.entails(p.leads_to(always(r))),
    ensures
        spec.entails(p.leads_to(tla_exists(|a: A| always(a_to_q(a).and(r))))),
        spec.entails(p.leads_to(tla_exists(|a: A| always(a_to_q(a)).and(always(r))))),
        spec.entails(p.leads_to(tla_exists(|a: A| always(a_to_q(a))).and(always(r)))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(tla_exists(|a: A| always(a_to_q(a)).and(always(r)))).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(tla_exists(|a: A| always(a_to_q(a)).and(always(r)))).satisfied_by(ex.suffix(i)) by {
            implies_apply_ex::<T>(ex, spec, p.leads_to(tla_exists(|a: A| always(a_to_q(a)))));
            implies_apply_ex::<T>(ex, spec, p.leads_to(always(r)));
            implies_apply_ex::<T>(ex.suffix(i), p, eventually(tla_exists(|a: A| always(a_to_q(a)))));
            implies_apply_ex::<T>(ex.suffix(i), p, eventually(always(r)));
            let witness_q_idx = eventually_choose_witness_ex::<T>(ex.suffix(i), tla_exists(|a: A| always(a_to_q(a))));
            let witness_r_idx = eventually_choose_witness_ex::<T>(ex.suffix(i), always(r));
            // Unwrap the existential to get a concrete witness_a
            tla_exists_unfold_ex::<T, A>(ex.suffix(i).suffix(witness_q_idx), |a: A| always(a_to_q(a)));
            let witness_a = tla_exists_choose_witness_ex::<T, A>(ex.suffix(i).suffix(witness_q_idx), |a: A| always(a_to_q(a)));
            if witness_q_idx < witness_r_idx {
                always_propagate_forwards_ex::<T>(ex.suffix(i).suffix(witness_q_idx), a_to_q(witness_a), (witness_r_idx - witness_q_idx) as nat);
                execution_equality::<T>(ex.suffix(i).suffix(witness_r_idx), ex.suffix(i).suffix(witness_q_idx).suffix((witness_r_idx - witness_q_idx) as nat));
                tla_exists_intro_by_witness_ex::<T, A>(ex.suffix(i).suffix(witness_r_idx), |a: A| always(a_to_q(a)).and(always(r)), witness_a);
                eventually_intro_by_witness_ex(ex.suffix(i), tla_exists(|a: A| always(a_to_q(a)).and(always(r))), witness_r_idx);
            } else {
                always_propagate_forwards_ex::<T>(ex.suffix(i).suffix(witness_r_idx), r, (witness_q_idx - witness_r_idx) as nat);
                execution_equality::<T>(ex.suffix(i).suffix(witness_q_idx), ex.suffix(i).suffix(witness_r_idx).suffix((witness_q_idx - witness_r_idx) as nat));
                tla_exists_intro_by_witness_ex::<T, A>(ex.suffix(i).suffix(witness_q_idx), |a: A| always(a_to_q(a)).and(always(r)), witness_a);
                eventually_intro_by_witness_ex(ex.suffix(i), tla_exists(|a: A| always(a_to_q(a)).and(always(r))), witness_q_idx);
            }
        };
    };
    assert forall |a: A| #![trigger a_to_q(a)] always(a_to_q(a)).and(always(r)) == always(a_to_q(a).and(r)) by {
        always_and_equality::<T>(a_to_q(a), r);
    }
    tla_exists_p_tla_exists_q_equality::<T, A>(
        |a: A| always(a_to_q(a)).and(always(r)),
        |a: A| always(a_to_q(a).and(r)),
    );
    tla_exists_p_tla_exists_q_equality::<T, A>(
        |a: A| always(a_to_q(a)).and(always(r)),
        |a: A| (|a: A| always(a_to_q(a)))(a).and(always(r)),
    );
    tla_exists_and_equality::<T, A>(|a: A| always(a_to_q(a)), always(r));
}

// Combine the conclusions of two leads_to if the conclusions are stable.
// pre:
//     spec |= p ~> \E a []q(a)
//     spec |= p ~> \E b []r(b)
// post:
//     spec |= p ~> \E ab [] (q(a) /\ r(b))
pub proof fn leads_to_exists_always_and_exists<T, A, B>(spec: TempPred<T>, p: TempPred<T>, a_to_q: spec_fn(A) -> TempPred<T>, b_to_r: spec_fn(B) -> TempPred<T>)
    requires
        spec.entails(p.leads_to(tla_exists(|a: A| always(a_to_q(a))))),
        spec.entails(p.leads_to(tla_exists(|b: B| always(b_to_r(b))))),
    ensures
        spec.entails(p.leads_to(tla_exists(|ab: (A, B)| always(a_to_q(ab.0)).and(always(b_to_r(ab.1)))))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(tla_exists(|ab: (A, B)| always(a_to_q(ab.0)).and(always(b_to_r(ab.1))))).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(tla_exists(|ab: (A, B)| always(a_to_q(ab.0)).and(always(b_to_r(ab.1))))).satisfied_by(ex.suffix(i)) by {
            implies_apply_ex::<T>(ex, spec, p.leads_to(tla_exists(|a: A| always(a_to_q(a)))));
            implies_apply_ex::<T>(ex, spec, p.leads_to(tla_exists(|b: B| always(b_to_r(b)))));

            implies_apply_ex::<T>(ex.suffix(i), p, eventually(tla_exists(|a: A| always(a_to_q(a)))));
            implies_apply_ex::<T>(ex.suffix(i), p, eventually(tla_exists(|b: B| always(b_to_r(b)))));

            let witness_q_idx = eventually_choose_witness_ex::<T>(ex.suffix(i), tla_exists(|a: A| always(a_to_q(a))));
            let witness_r_idx = eventually_choose_witness_ex::<T>(ex.suffix(i), tla_exists(|b: B| always(b_to_r(b))));

            // Unwrap the existentials to get concrete witnesses
            tla_exists_unfold_ex::<T, A>(ex.suffix(i).suffix(witness_q_idx), |a: A| always(a_to_q(a)));
            let witness_a = tla_exists_choose_witness_ex::<T, A>(ex.suffix(i).suffix(witness_q_idx), |a: A| always(a_to_q(a)));

            tla_exists_unfold_ex::<T, B>(ex.suffix(i).suffix(witness_r_idx), |b: B| always(b_to_r(b)));
            let witness_b = tla_exists_choose_witness_ex::<T, B>(ex.suffix(i).suffix(witness_r_idx), |b: B| always(b_to_r(b)));

            if witness_q_idx < witness_r_idx {
                // Propagate always(a_to_q(witness_a)) forward to witness_r_idx
                always_propagate_forwards_ex::<T>(ex.suffix(i).suffix(witness_q_idx), a_to_q(witness_a), (witness_r_idx - witness_q_idx) as nat);
                execution_equality::<T>(ex.suffix(i).suffix(witness_r_idx), ex.suffix(i).suffix(witness_q_idx).suffix((witness_r_idx - witness_q_idx) as nat));
                // At witness_r_idx, both always(a_to_q(witness_a)) and always(b_to_r(witness_b)) hold
                tla_exists_intro_by_witness_ex::<T, (A, B)>(ex.suffix(i).suffix(witness_r_idx), |ab: (A, B)| always(a_to_q(ab.0)).and(always(b_to_r(ab.1))), (witness_a, witness_b));
                eventually_intro_by_witness_ex(ex.suffix(i), tla_exists(|ab: (A, B)| always(a_to_q(ab.0)).and(always(b_to_r(ab.1)))), witness_r_idx);
            } else {
                // Propagate always(b_to_r(witness_b)) forward to witness_q_idx
                always_propagate_forwards_ex::<T>(ex.suffix(i).suffix(witness_r_idx), b_to_r(witness_b), (witness_q_idx - witness_r_idx) as nat);
                execution_equality::<T>(ex.suffix(i).suffix(witness_q_idx), ex.suffix(i).suffix(witness_r_idx).suffix((witness_q_idx - witness_r_idx) as nat));
                // At witness_q_idx, both always(a_to_q(witness_a)) and always(b_to_r(witness_b)) hold
                tla_exists_intro_by_witness_ex::<T, (A, B)>(ex.suffix(i).suffix(witness_q_idx), |ab: (A, B)| always(a_to_q(ab.0)).and(always(b_to_r(ab.1))), (witness_a, witness_b));
                eventually_intro_by_witness_ex(ex.suffix(i), tla_exists(|ab: (A, B)| always(a_to_q(ab.0)).and(always(b_to_r(ab.1)))), witness_q_idx);
            }
        };
    };
}

// Add always(c) to both side of leads_to.
// pre:
//     spec |= p ~> q
// post:
//     spec |= (p /\ []c) ~> (q /\ []c)
pub broadcast proof fn leads_to_with_always<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, c: TempPred<T>)
    requires spec.entails(p.leads_to(q)),
    ensures #[trigger] spec.entails(p.and(always(c)).leads_to(q.and(always(c)))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.and(always(c)).leads_to(q.and(always(c))).satisfied_by(ex) by {
        implies_apply_ex::<T>(ex, spec, p.leads_to(q));
        leads_to_unfold_ex::<T>(ex, p, q);
        assert forall |i: nat| p.and(always(c)).satisfied_by(#[trigger] ex.suffix(i)) implies eventually(q.and(always(c))).satisfied_by(ex.suffix(i)) by {
            implies_apply_ex::<T>(ex.suffix(i), p, eventually(q));
            let witness_idx = eventually_choose_witness_ex::<T>(ex.suffix(i), q);
            always_propagate_forwards_ex::<T>(ex.suffix(i), c, witness_idx);
            eventually_intro_by_witness_ex::<T>(ex.suffix(i), q.and(always(c)), witness_idx);
        };
    };
}

// Prove p leads_to always q by showing that q is preserved.
// pre:
//     spec |= [](q /\ next => q')
//     spec |= []next
//     spec |= p ~> q
// post:
//     spec |= p ~> []q
pub proof fn leads_to_stable<T>(spec: TempPred<T>, next: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires
        spec.entails(always(q.and(next).implies(later(q)))),
        spec.entails(always(next)),
        spec.entails(p.leads_to(q)),
    ensures spec.entails(p.leads_to(always(q))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(always(q)).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(always(q)).satisfied_by(ex.suffix(i)) by {
            implies_apply_ex::<T>(ex, spec, p.leads_to(q));
            leads_to_unfold_ex::<T>(ex, p, q);
            implies_apply_ex::<T>(ex.suffix(i), p, eventually(q));
            let witness_idx = eventually_choose_witness_ex::<T>(ex.suffix(i), q);

            implies_apply_ex::<T>(ex, spec, always(q.and(next).implies(later(q))));
            always_propagate_forwards_ex::<T>(ex, q.and(next).implies(later(q)), i);
            always_propagate_forwards_ex::<T>(ex.suffix(i), q.and(next).implies(later(q)), witness_idx);

            implies_apply_ex::<T>(ex, spec, always(next));
            always_propagate_forwards_ex::<T>(ex, next, i);
            always_propagate_forwards_ex::<T>(ex.suffix(i), next, witness_idx);

            assert forall |j| #[trigger] q.satisfied_by(ex.suffix(i).suffix(witness_idx).suffix(j)) by {
                assert forall |idx| q.satisfied_by(#[trigger] ex.suffix(i).suffix(witness_idx).suffix(idx))
                && next.satisfied_by(ex.suffix(i).suffix(witness_idx).suffix(idx))
                implies q.satisfied_by(ex.suffix(i).suffix(witness_idx).suffix(idx + 1)) by {
                    implies_apply_ex::<T>(ex.suffix(i).suffix(witness_idx).suffix(idx), q.and(next), later(q));
                    execution_equality::<T>(ex.suffix(i).suffix(witness_idx).suffix(idx + 1), ex.suffix(i).suffix(witness_idx).suffix(idx).suffix(1));
                };
                next_preserves_inv_rec_ex::<T>(ex.suffix(i).suffix(witness_idx), next, q, j);
            };

            eventually_intro_by_witness_ex::<T>(ex.suffix(i), always(q), witness_idx);
        };
    };
}

// Prove p leads_to always q by showing that q is preserved.
// pre:
//     spec |= [](q /\ next => q')
//     spec |= []next
//     spec |= p ~> exists q
// post:
//     spec |= p ~> exists []q
pub proof fn leads_to_exists_stable<T, A>(spec: TempPred<T>, next: ActionPred<T>, p: TempPred<T>, a_to_q: spec_fn(A) -> StatePred<T>)
    requires
        spec.entails(p.leads_to(tla_exists(|a: A| lift_state(a_to_q(a))))),
        spec.entails(always(lift_action(next))),
        forall |s, s_prime| forall |a| #[trigger] a_to_q(a)(s) && #[trigger] next(s, s_prime) ==> a_to_q(a)(s_prime),
    ensures
        spec.entails(p.leads_to(tla_exists(|a: A| always(lift_state(a_to_q(a)))))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(tla_exists(|a: A| always(lift_state(a_to_q(a))))).satisfied_by(ex) by {
        entails_apply_ex::<T>(ex, spec, p.leads_to(tla_exists(|a: A| lift_state(a_to_q(a)))));
        entails_apply_ex::<T>(ex, spec, always(lift_action(next)));
        leads_to_unfold_ex::<T>(ex, p, tla_exists(|a: A| lift_state(a_to_q(a))));
        always_unfold_ex::<T>(ex, lift_action(next));
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(tla_exists(|a: A| always(lift_state(a_to_q(a))))).satisfied_by(ex.suffix(i)) by {
            always_propagate_forwards_ex::<T>(ex, lift_action(next), i);
            let witness_i = eventually_choose_witness_ex::<T>(ex.suffix(i), tla_exists(|a: A| lift_state(a_to_q(a))));
            tla_exists_unfold_ex::<T, A>(ex.suffix(i).suffix(witness_i), |a: A| lift_state(a_to_q(a)));
            always_propagate_forwards_ex::<T>(ex.suffix(i), lift_action(next), witness_i);
            let witness_a = tla_exists_choose_witness_ex::<T, A>(ex.suffix(i).suffix(witness_i), |a: A| lift_state(a_to_q(a)));
            assert forall |j| #[trigger] lift_state(a_to_q(witness_a)).satisfied_by(ex.suffix(i).suffix(witness_i).suffix(j)) by {
                always_propagate_forwards_ex::<T>(ex.suffix(i).suffix(witness_i), lift_action(next), j);
                next_preserves_inv_rec_ex::<T>(ex.suffix(i).suffix(witness_i), lift_action(next), lift_state(a_to_q(witness_a)), j);
            }
            tla_exists_intro_by_witness_ex::<T, A>(ex.suffix(i).suffix(witness_i), |a: A| always(lift_state(a_to_q(a))), witness_a);
            eventually_intro_by_witness_ex::<T>(ex.suffix(i), tla_exists(|a: A| always(lift_state(a_to_q(a)))), witness_i);
        };
    };
}

// Sandwich leads-to with or r.
// pre:
//     spec |= p ~> q
// post:
//     spec |= p \/ r ~> q \/ r
pub proof fn leads_to_framed_by_or<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires spec.entails(p.leads_to(q)),
    ensures spec.entails(p.or(r).leads_to(q.or(r))),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.or(r).leads_to(q.or(r)).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.or(r).satisfied_by(ex.suffix(i)) implies eventually(q.or(r)).satisfied_by(ex.suffix(i)) by {
            implies_apply_ex(ex, spec, p.leads_to(q));
            leads_to_unfold_ex(ex, p, q);
            if p.satisfied_by(ex.suffix(i)) {
                implies_apply_ex(ex.suffix(i), p, eventually(q));
                let witness_idx = eventually_choose_witness_ex(ex.suffix(i), q);
                eventually_intro_by_witness_ex(ex.suffix(i), q.or(r), witness_idx);
            } else {
                let witness_idx = 0;
                execution_equality(ex.suffix(i), ex.suffix(i).suffix(0));
                eventually_intro_by_witness_ex(ex.suffix(i), q.or(r), witness_idx);
            }
        }
    }
}

// Combine two leads-to with a shortcut.
// pre:
//     spec |= p ~> q \/ s
//     spec |= q ~> r \/ s
// post:
//     spec |= p ~> r \/ s
pub proof fn leads_to_shortcut<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>, s: TempPred<T>)
    requires
        spec.entails(p.leads_to(q.or(s))),
        spec.entails(q.leads_to(r.or(s))),
    ensures spec.entails(p.leads_to(r.or(s))),
{
    leads_to_framed_by_or(spec, q, r.or(s), s);
    temp_pred_equality(r.or(s).or(s), r.or(s));
    leads_to_trans(spec, p, q.or(s), r.or(s));
}

// usage: leads_to_greater_until!(spec, p, p_n, max)
// Prove p leads_to p_n(max) by showing that for each n < max, p_n(n) leads_to p_n(n + 1).
// pre:
//     forall |n: nat|, n < max ==> spec |= p_n(n) ~> p_n(n + 1)
//     p |= p(n) for some n <= max
// post:
//     spec |= p ~> p_n(max)
pub proof fn leads_to_greater_until<T>(spec: TempPred<T>, p: TempPred<T>, p_n: spec_fn(nat) -> TempPred<T>, max: nat)
    requires
        forall |ex: Execution<T>| #[trigger] p.satisfied_by(ex) ==> exists |n: nat| (n <= max && #[trigger] p_n(n).satisfied_by(ex)),
        forall |n: nat| #![trigger p_n(n)] n < max ==> spec.entails(p_n(n).leads_to(p_n((n + 1) as nat))),
    ensures
        spec.entails(p.leads_to(p_n(max))),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies p.leads_to(p_n(max)).satisfied_by(ex) by {
        assert forall |i: nat| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(p_n(max)).satisfied_by(ex.suffix(i)) by {
            let witness_n = choose |n: nat| n <= max && #[trigger] p_n(n).satisfied_by(ex.suffix(i));
            leads_to_greater_until_rec(spec, p_n, witness_n, max);
            entails_apply_ex::<T>(ex, spec, p_n(witness_n).leads_to(p_n(max)));
            leads_to_is_stable(p_n(witness_n), p_n(max));
            stable_unfold_ex::<T>(ex, p_n(witness_n).leads_to(p_n(max)));
            leads_to_unfold_ex::<T>(ex.suffix(i), p_n(witness_n), p_n(max));
            execution_equality::<T>(ex.suffix(i), ex.suffix(i).suffix(0));
        };
    };
}

// this helper can be used standalone
// usage: leads_to_greater_until_rec!(spec, p_n, n, max)
// Prove p_n(n) leads_to p_n(max) by showing that for each n < max, p_n(n) leads_to p_n(n + 1).
// pre:
//     forall |n: nat|, n < max ==> spec |= p_n(n) ~> p_n(n + 1)
//     n <= max
// post:
//     spec |= p_n(n) ~> p_n(max)
pub proof fn leads_to_greater_until_rec<T>(spec: TempPred<T>, p_n: spec_fn(nat) -> TempPred<T>, n: nat, max: nat)
    requires
        forall |n: nat| #![trigger p_n(n)] n < max ==> spec.entails(p_n(n).leads_to(p_n((n + 1) as nat))),
        n <= max,
    ensures
        spec.entails(p_n(n).leads_to(p_n(max))),
    decreases (max - n),
{
    if n < max {
        leads_to_greater_until_rec(spec, p_n, (n + 1) as nat, max);
        leads_to_trans(spec, p_n(n), p_n((n + 1) as nat), p_n(max));
    } else {
        leads_to_self(p_n(max));
    }
}

// Concluding p(n) ~> p(0) using ranking functions, with a step of one.
// pre:
//     forall |n: nat|, n > 0 ==> spec |= p(n) ~> p(n - 1)
// post:
//     forall |n: nat|, spec |= p(n) ~> p(0).
pub proof fn leads_to_rank_step_one<T>(spec: TempPred<T>, p: spec_fn(nat) -> TempPred<T>)
    requires
        forall |n: nat| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as nat)))),
    ensures
        forall |n: nat| #[trigger] spec.entails(p(n).leads_to(p(0))),
{
    let pre = {
        forall |n: nat| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as nat))))
    };
    assert forall |n: nat| pre implies #[trigger] spec.entails(p(n).leads_to(p(0))) by {
        leads_to_rank_step_one_rec(spec, p, n);
    }
}

proof fn leads_to_rank_step_one_rec<T>(spec: TempPred<T>, p: spec_fn(nat) -> TempPred<T>, n: nat)
    requires
        forall |n: nat| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as nat)))),
    ensures
        spec.entails(p(n).leads_to(p(0))),
    decreases n,
{
    if n > 0 {
        // p(n) ~> p(n - 1), p(n - 1) ~> p(0)
        // combine with leads-to transitivity
        leads_to_rank_step_one_rec(spec, p, (n - 1) as nat);
        leads_to_trans_n!(spec, p(n), p((n - 1) as nat), p(0));
    } else {
        // p(0) ~> p(0) trivially
        leads_to_self(p(0));
    }
}

// usize version of the proof rule leads_to_rank_step_one.
pub proof fn leads_to_rank_step_one_usize<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>)
    requires
        forall |n: usize| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as usize)))),
    ensures
        forall |n: usize| #[trigger] spec.entails(p(n).leads_to(p(0))),
{
    let pre = {
        forall |n: usize| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as usize))))
    };
    assert forall |n: usize| pre implies #[trigger] spec.entails(p(n).leads_to(p(0))) by {
        leads_to_rank_step_one_usize_rec(spec, p, n);
    }
}

proof fn leads_to_rank_step_one_usize_rec<T>(spec: TempPred<T>, p: spec_fn(usize) -> TempPred<T>, n: usize)
    requires
        forall |n: usize| #![trigger p(n)] (n > 0 ==> spec.entails(p(n).leads_to(p((n - 1) as usize)))),
    ensures
        spec.entails(p(n).leads_to(p(0))),
    decreases n,
{
    if n > 0 {
        // p(n) ~> p(n - 1), p(n - 1) ~> p(0)
        // combine with leads-to transitivity
        leads_to_rank_step_one_usize_rec(spec, p, (n - 1) as usize);
        leads_to_trans_n!(spec, p(n), p((n - 1) as usize), p(0));
    } else {
        // p(0) ~> p(0) trivially
        leads_to_self(p(0));
    }
}

// Returns true iff some element satisfying p has nothing strictly below it that satisfies p.
// Here lt(d, c) says that d is strictly below c.
pub open spec fn has_minimal<A>(lt: spec_fn(A, A) -> bool, p: spec_fn(A) -> bool) -> bool {
    exists |m: A| #[trigger] p(m) && forall |d: A| lt(d, m) ==> !#[trigger] p(d)
}

// Returns true iff `lt` is well-founded, i.e., every satisfiable predicate has a minimal element.
pub open spec fn well_founded<A>(lt: spec_fn(A, A) -> bool) -> bool {
    forall |p: spec_fn(A) -> bool| (exists |c: A| #[trigger] p(c)) ==> #[trigger] has_minimal(lt, p)
}

// Prove well-foundedness by a ranking function to natural numbers.
// pre:
//     forall |d, c|, lt(d, c) ==> rank(d) < rank(c)
// post:
//     lt is well-founded
pub proof fn well_founded_by_rank<A>(lt: spec_fn(A, A) -> bool, rank: spec_fn(A) -> nat)
    requires forall |d: A, c: A| #[trigger] lt(d, c) ==> rank(d) < rank(c),
    ensures well_founded(lt),
{
    assert forall |p: spec_fn(A) -> bool| (exists |c: A| #[trigger] p(c)) implies #[trigger] has_minimal(lt, p) by {
        well_founded_by_rank_rec(lt, rank, p, choose |c: A| #[trigger] p(c));
    }
}

proof fn well_founded_by_rank_rec<A>(lt: spec_fn(A, A) -> bool, rank: spec_fn(A) -> nat, p: spec_fn(A) -> bool, c: A)
    requires
        forall |d: A, c: A| #[trigger] lt(d, c) ==> rank(d) < rank(c),
        p(c),
    ensures has_minimal(lt, p),
    decreases rank(c),
{
    if exists |d: A| lt(d, c) && #[trigger] p(d) {
        well_founded_by_rank_rec(lt, rank, p, choose |d: A| lt(d, c) && #[trigger] p(d));
    }
}

// The Lattice Rule from Figure 5 of "The Temporal Logic of Actions" (Lamport, 1994).
// It generalizes leads_to_rank_step_one from counting down on natural numbers to any well-founded order.
// pre:
//     lt is well-founded
//     forall |c|, spec |= h(c) ~> (g \/ exists |d| lt(d, c) /\ h(d))
// post:
//     forall |c|, spec |= h(c) ~> g
//     spec |= (exists |c| h(c)) ~> g
//
// The premise says that from h(c) the system either reaches g or moves to h(d) for some d strictly below c.
// The set S of the original rule is the type A here; to use a subset of A, restrict lt and h to that subset.
pub proof fn leads_to_lattice<T, A>(spec: TempPred<T>, lt: spec_fn(A, A) -> bool, h: spec_fn(A) -> TempPred<T>, g: TempPred<T>)
    requires
        well_founded(lt),
        forall |c: A| #![trigger h(c)] spec.entails(h(c).leads_to(g.or(tla_exists(|d: A| lift_state(|s: T| lt(d, c)).and(h(d)))))),
    ensures
        forall |c: A| #![trigger h(c)] spec.entails(h(c).leads_to(g)),
        spec.entails(tla_exists(h).leads_to(g)),
{
    let bad = |c: A| !spec.entails(h(c).leads_to(g));
    assert forall |c: A| #![trigger h(c)] spec.entails(h(c).leads_to(g)) by {
        if bad(c) {
            // Take a minimal counterexample m and show that it is not a counterexample.
            assert(has_minimal(lt, bad));
            let m = choose |m: A| #[trigger] bad(m) && forall |d: A| lt(d, m) ==> !#[trigger] bad(d);
            let lower = |d: A| lift_state(|s: T| lt(d, m)).and(h(d));
            assert forall |ex| #[trigger] spec.satisfied_by(ex) implies h(m).leads_to(g).satisfied_by(ex) by {
                assert forall |i: nat| #[trigger] h(m).satisfied_by(ex.suffix(i)) implies eventually(g).satisfied_by(ex.suffix(i)) by {
                    instantiate_entailed_leads_to_ex::<T>(ex, i, spec, h(m), g.or(tla_exists(lower)));
                    let j = eventually_choose_witness_ex::<T>(ex.suffix(i), g.or(tla_exists(lower)));
                    if !g.satisfied_by(ex.suffix(i).suffix(j)) {
                        // The system moved to h(d) for some d strictly below m, and h(d) ~> g since d is not a counterexample.
                        let d = tla_exists_choose_witness_ex::<T, A>(ex.suffix(i).suffix(j), lower);
                        assert(lower(d).satisfied_by(ex.suffix(i).suffix(j)));
                        assert(!bad(d));
                        execution_equality::<T>(ex.suffix(i).suffix(j), ex.suffix(i + j));
                        instantiate_entailed_leads_to_ex::<T>(ex, i + j, spec, h(d), g);
                        let k = eventually_choose_witness_ex::<T>(ex.suffix(i + j), g);
                        execution_equality::<T>(ex.suffix(i).suffix(j + k), ex.suffix(i + j).suffix(k));
                    }
                }
            }
        }
    }
    leads_to_exists_intro::<T, A>(spec, h, g);
}

// Prove monotinicity holds
// This lemma help to prove precondition of iterative_esr
// pre:
//     spec |= []next
//     forall |s: T, s_prime: T| #[trigger] next(s, s_prime) && p(n)(s) ==> exists |m: nat| m <= n && p(m)(s_prime)
// post:
//     spec |= p(n) ~> [] (exists |m: nat| m <= n && p(m))
pub proof fn next_monotonic_to_always_exists<T>(spec: TempPred<T>, next: ActionPred<T>, p: spec_fn(nat) -> StatePred<T>)
    requires
        spec.entails(always(lift_action(next))),
        forall |n: nat| #![trigger p(n)] (forall |s: T, s_prime: T| #[trigger] next(s, s_prime) && p(n)(s) ==> exists |m: nat| m <= n && #[trigger] p(m)(s_prime)),
    ensures
        forall |n: nat| spec.entails(always(lift_state(#[trigger] p(n)).implies(always(tla_exists(|m: nat| lift_state(|s| m <= n).and(lift_state(p(m)))))))),
{
    assert forall |n: nat| spec.entails(always(lift_state(#[trigger] p(n)).implies(always(tla_exists(|m: nat| lift_state(|s: T| m <= n).and(lift_state(p(m)))))))) by {
        let q_n = tla_exists(|m: nat| lift_state(|s: T| m <= n).and(lift_state(p(m))));

        assert forall |ex| #[trigger] spec.satisfied_by(ex) implies always(lift_state(p(n)).implies(always(q_n))).satisfied_by(ex) by {
            entails_apply_ex::<T>(ex, spec, always(lift_action(next)));
            always_unfold_ex::<T>(ex, lift_action(next));

            assert forall |i: nat| lift_state(p(n)).satisfied_by(#[trigger] ex.suffix(i)) implies always(q_n).satisfied_by(ex.suffix(i)) by {
                // Base: p(n) holds at i, so q_n holds at i with witness m = n
                assert(q_n.satisfied_by(ex.suffix(i))) by {
                    assert(lift_state(|s: T| n <= n).and(lift_state(p(n))).satisfied_by(ex.suffix(i)));
                    tla_exists_intro_by_witness_ex::<T, nat>(ex.suffix(i), |m: nat| lift_state(|s: T| m <= n).and(lift_state(p(m))), n);
                };

                // next holds at all suffixes of ex.suffix(i)
                assert forall |idx: nat| lift_action(next).satisfied_by(#[trigger] ex.suffix(i).suffix(idx)) by {
                    execution_equality::<T>(ex.suffix(i + idx), ex.suffix(i).suffix(idx));
                };

                // q_n is preserved by next
                assert forall |idx: nat| q_n.satisfied_by(#[trigger] ex.suffix(i).suffix(idx)) && lift_action(next).satisfied_by(ex.suffix(i).suffix(idx)) implies q_n.satisfied_by(ex.suffix(i).suffix(idx + 1)) by {
                    let m_witness = tla_exists_choose_witness_ex::<T, nat>(ex.suffix(i).suffix(idx), |m: nat| lift_state(|s: T| m <= n).and(lift_state(p(m))));
                    let s = ex.suffix(i).suffix(idx).head();
                    let s_prime = ex.suffix(i).suffix(idx).head_next();
                    assert(next(s, s_prime));
                    assert(p(m_witness)(s));
                    assert(exists |m_prime: nat| m_prime <= m_witness && #[trigger] p(m_prime)(s_prime));
                    let m_prime = choose |m_prime: nat| m_prime <= m_witness && #[trigger] p(m_prime)(s_prime);
                    assert(m_prime <= n);
                    execution_equality::<T>(ex.suffix(i).suffix(idx + 1), ex.suffix(i).suffix(idx).suffix(1));
                    assert(lift_state(|s: T| m_prime <= n).and(lift_state(p(m_prime))).satisfied_by(ex.suffix(i).suffix(idx + 1)));
                    tla_exists_intro_by_witness_ex::<T, nat>(ex.suffix(i).suffix(idx + 1), |m: nat| lift_state(|s: T| m <= n).and(lift_state(p(m))), m_prime);
                };

                // By induction, q_n holds at all future suffixes
                assert forall |j: nat| #[trigger] q_n.satisfied_by(ex.suffix(i).suffix(j)) by {
                    next_preserves_inv_rec_ex::<T>(ex.suffix(i), lift_action(next), q_n, j);
                };
            };
        };
    };
}

// Proving p leads to q vacuously.
// pre:
//     spec |= []r
//     p /\ r == false
// post:
//     spec |= p ~> q
pub proof fn vacuous_leads_to<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, r: TempPred<T>)
    requires
        spec.entails(always(r)),
        p.and(r) == false_pred::<T>(),
    ensures
        spec.entails(p.leads_to(q)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(q).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(q).satisfied_by(ex.suffix(i)) by {
            assert_by(!p.satisfied_by(ex.suffix(i)), {
                implies_apply_ex::<T>(ex, spec, always(r));
                assert(r.satisfied_by(ex.suffix(i)));
                if p.satisfied_by(ex.suffix(i)) {
                    assert(p.and(r).satisfied_by(ex.suffix(i)));
                    assert(p.and(r) != false_pred::<T>());
                }
            });
        }
    }
}

// Proving false implies any vacuously.
// post:
//     spec |= false => any
pub broadcast proof fn false_implies_anything<T>(spec: TempPred<T>, any: TempPred<T>)
    ensures #[trigger] spec.entails(false_pred().implies(any)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies false_pred().implies(any).satisfied_by(ex) by {
        if false_pred().satisfied_by(ex) {
            assert(false);
        }
    }
}

// Proving false implies any vacuously.
// post:
//     false |= any
pub broadcast proof fn false_entails_anything<T>(any: TempPred<T>)
    ensures #[trigger] false_pred().entails(any),
{
    assert forall |ex| #[trigger] false_pred().satisfied_by(ex) implies any.satisfied_by(ex) by {
        assert(false);
    }
}

// Proving false leads to p vacuously.
// post:
//     spec |= false ~> p
pub broadcast proof fn false_leads_to_anything<T>(spec: TempPred<T>, any: TempPred<T>)
    ensures #[trigger] spec.entails(false_pred().leads_to(any)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies false_pred().leads_to(any).satisfied_by(ex) by {
        assert forall |i| #[trigger] false_pred().satisfied_by(ex.suffix(i)) implies eventually(any).satisfied_by(ex.suffix(i)) by {
            assert(false);
        }
    }
}

// Proving eventually true.
// Not broadcast: Verus cannot call a zero-argument broadcast lemma directly (https://github.com/verus-lang/verus/issues/3364).
// post:
//     |= <>true
pub proof fn eventually_true<T>()
    ensures
        valid(eventually(true_pred::<T>())),
{
    assert forall |ex| #[trigger] eventually(true_pred::<T>()).satisfied_by(ex) by {
        assert(true_pred::<T>().satisfied_by(ex.suffix(0)));
    }
}

// Proving p leads to q by borrowing the inv.
// pre:
//     spec |= p /\ inv ~> q
//     spec |= []inv
// post:
//     spec |= p ~> q
pub proof fn leads_to_by_borrowing_inv<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>, inv: TempPred<T>)
    requires
        spec.entails(p.and(inv).leads_to(q)),
        spec.entails(always(inv)),
    ensures
        spec.entails(p.leads_to(q)),
{
    assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p.leads_to(q).satisfied_by(ex) by {
        assert forall |i| #[trigger] p.satisfied_by(ex.suffix(i)) implies eventually(q).satisfied_by(ex.suffix(i)) by {
            instantiate_entailed_always_ex(ex, i, spec, inv);
            instantiate_entailed_leads_to_ex(ex, i, spec, p.and(inv), q);
        }
    }
}

// Prove leads to by monotonicity
// pre:
//      forall n. spec |= []p(n) ~> []q(n)
//      forall n. spec |= [](p(n) ==> [](exists |m| m <= n /\ p(m))
//      forall n. n > 0 ==> spec |= []q(n) ~> !p(n)
// post:
//      forall n. spec |= p(n) ~> []p(0)
//
// This lemma is used for reasoning about monotonic updates. Here p and q takes a ranking function (nat).
// The first premise is ESR, the second premise says that the ranking for p never increases, and the third premise says
// that if the ranking has not reached 0 and q(n) always holds, then the system eventually invalidates p(n).
// The second and the third premised combined proves that if q(n) holds stably, then the ranking for p eventually decreases.
pub proof fn iterative_esr<T>(spec: TempPred<T>, p: spec_fn(nat) -> TempPred<T>, q: spec_fn(nat) -> TempPred<T>)
    requires
        forall |n| #![trigger p(n)] spec.entails(always(p(n)).leads_to(always(q(n)))),
        forall |n| #![trigger p(n)] spec.entails(always(p(n).implies(always(tla_exists(|m: nat| lift_state(|s| m <= n).and(p(m))))))),
        forall |n: nat| #![trigger p(n)] n > 0 ==> spec.entails(always(q(n)).leads_to(not(p(n)))),
    ensures
        forall |n| #![trigger p(n)] spec.entails(p(n).leads_to(always(p(0)))),
{
    // Apply the Lattice Rule on natural numbers ordered by <, with h = p and g = []p(0).
    let lt = |d: nat, c: nat| d < c;
    let g = always(p(0));
    well_founded_by_rank::<nat>(lt, |n: nat| n);
    assert forall |c: nat| #![trigger p(c)] spec.entails(p(c).leads_to(g.or(tla_exists(|d: nat| lift_state(|s: T| lt(d, c)).and(p(d)))))) by {
        let lower = |d: nat| lift_state(|s: T| lt(d, c)).and(p(d));
        let below = |m: nat| lift_state(|s| m <= c).and(p(m));
        assert forall |ex| #[trigger] spec.satisfied_by(ex) implies p(c).leads_to(g.or(tla_exists(lower))).satisfied_by(ex) by {
            assert forall |i: nat| #[trigger] p(c).satisfied_by(ex.suffix(i)) implies eventually(g.or(tla_exists(lower))).satisfied_by(ex.suffix(i)) by {
                instantiate_entailed_always_ex::<T>(ex, i, spec, p(c).implies(always(tla_exists(below))));
                assert(always(tla_exists(below)).satisfied_by(ex.suffix(i)));
                if c == 0 {
                    // The ranking cannot go below 0, so p(0) holds from now on.
                    assert forall |j: nat| #[trigger] p(0).satisfied_by(ex.suffix(i).suffix(j)) by {
                        assert(tla_exists(below).satisfied_by(ex.suffix(i).suffix(j)));
                        let m = tla_exists_choose_witness_ex::<T, nat>(ex.suffix(i).suffix(j), below);
                        assert(below(m).satisfied_by(ex.suffix(i).suffix(j)));
                    }
                    execution_equality::<T>(ex.suffix(i), ex.suffix(i).suffix(0));
                    eventually_intro_by_witness_ex::<T>(ex.suffix(i), g.or(tla_exists(lower)), 0);
                } else if always(p(c)).satisfied_by(ex.suffix(i)) {
                    // []p(c) ~> []q(c) ~> !p(c) contradicts []p(c).
                    leads_to_trans(spec, always(p(c)), always(q(c)), not(p(c)));
                    instantiate_entailed_leads_to_ex::<T>(ex, i, spec, always(p(c)), not(p(c)));
                    let j = eventually_choose_witness_ex::<T>(ex.suffix(i), not(p(c)));
                    assert(p(c).satisfied_by(ex.suffix(i).suffix(j)));
                    assert(false);
                } else {
                    // p(c) fails at some point, and since the ranking never increases, p(m) holds there for some m < c.
                    let j = choose |j: nat| !#[trigger] p(c).satisfied_by(ex.suffix(i).suffix(j));
                    assert(tla_exists(below).satisfied_by(ex.suffix(i).suffix(j)));
                    let m = tla_exists_choose_witness_ex::<T, nat>(ex.suffix(i).suffix(j), below);
                    assert(below(m).satisfied_by(ex.suffix(i).suffix(j)));
                    assert(lower(m).satisfied_by(ex.suffix(i).suffix(j)));
                    tla_exists_intro_by_witness_ex::<T, nat>(ex.suffix(i).suffix(j), lower, m);
                    eventually_intro_by_witness_ex::<T>(ex.suffix(i), g.or(tla_exists(lower)), j);
                }
            }
        }
    }
    leads_to_lattice::<T, nat>(spec, lt, p, g);
}

// Priming a state predicate gives a state predicate on the next state.
// This lets action-level facts (over s and s_prime) discharge obligations that mention later(lift_state(p)).
// post:
//     later(lift_state(p)) == lift_state_prime(p)
pub broadcast proof fn later_lift_state_equality<T>(p: StatePred<T>)
    ensures #[trigger] later(lift_state(p)) == lift_state_prime(p),
{
    assert forall |ex: Execution<T>| #[trigger] later(lift_state(p)).satisfied_by(ex) == lift_state_prime(p).satisfied_by(ex) by {
        assert(ex.suffix(1).head() == ex.head_next());
    };
    temp_pred_equality(later(lift_state(p)), lift_state_prime(p));
}

// Priming distributes over the boolean connectives.
// post:
//     later(p /\ q) == later(p) /\ later(q)
pub broadcast proof fn later_and_equality<T>(p: TempPred<T>, q: TempPred<T>)
    ensures #[trigger] later(p.and(q)) == later(p).and(later(q)),
{
    temp_pred_equality(later(p.and(q)), later(p).and(later(q)));
}

// post:
//     later(p \/ q) == later(p) \/ later(q)
pub broadcast proof fn later_or_equality<T>(p: TempPred<T>, q: TempPred<T>)
    ensures #[trigger] later(p.or(q)) == later(p).or(later(q)),
{
    temp_pred_equality(later(p.or(q)), later(p).or(later(q)));
}

// post:
//     later(p => q) == later(p) => later(q)
pub broadcast proof fn later_implies_equality<T>(p: TempPred<T>, q: TempPred<T>)
    ensures #[trigger] later(p.implies(q)) == later(p).implies(later(q)),
{
    temp_pred_equality(later(p.implies(q)), later(p).implies(later(q)));
}

// post:
//     later(~p) == ~later(p)
pub broadcast proof fn later_not_equality<T>(p: TempPred<T>)
    ensures #[trigger] later(not(p)) == not(later(p)),
{
    temp_pred_equality(later(not(p)), not(later(p)));
}

// A valid temporal predicate is stable.
// pre:
//     |= p
// post:
//     |= stable(p)
pub broadcast proof fn valid_p_is_stable<T>(p: TempPred<T>)
    requires valid(p),
    ensures valid(#[trigger] stable(p)),
{
    valid_p_implies_always_p(p);
}

// Necessitation: a valid temporal predicate always holds.
// This is not an equivalence: spec |= []p does not give |= p (take spec = false); see valid_always_equality.
// pre:
//     |= p
// post:
//     spec |= []p
pub broadcast proof fn valid_implies_entails_always<T>(spec: TempPred<T>, p: TempPred<T>)
    requires valid(p),
    ensures #[trigger] spec.entails(always(p)),
{
    valid_p_implies_always_p(p);
}

// Necessitation as an equivalence on validity.
// post:
//     |= []p <==> |= p
pub broadcast proof fn valid_always_equality<T>(p: TempPred<T>)
    ensures #[trigger] valid(always(p)) <==> valid(p),
{
    if valid(always(p)) {
        assert forall |ex: Execution<T>| #[trigger] p.satisfied_by(ex) by {
            always_apply_ex(ex, p);
        }
    }
    if valid(p) {
        valid_p_implies_always_p(p);
    }
}

// The lemmas below turn first-order facts about states (and pairs of states) into temporal facts,
// so that callers never need to reason about executions.

// An invariant that is the conjunction of a family of state predicates over a domain holds
// iff every member of the family in the domain is an invariant.
// The domain may be infinite: pass ISet::full() for the whole type, or s.to_iset() for a Set s.
// pre:
//     forall s. p(s) <==> (forall a in domain. a_to_p(a)(s))
// post:
//     spec |= []p <==> (forall a in domain. spec |= []a_to_p(a))
pub proof fn spec_entails_always_lift_state_forall_within_domain_equality<T, A>(spec: TempPred<T>, a_to_p: spec_fn(A) -> StatePred<T>, domain: ISet<A>, p: StatePred<T>)
    requires forall |s: T| #[trigger] p(s) <==> (forall |a: A| domain.contains(a) ==> #[trigger] a_to_p(a)(s)),
    ensures spec.entails(always(lift_state(p))) <==> (forall |a: A| domain.contains(a) ==> spec.entails(always(lift_state(#[trigger] a_to_p(a))))),
{
    if spec.entails(always(lift_state(p))) {
        assert forall |a: A| domain.contains(a) implies spec.entails(always(lift_state(#[trigger] a_to_p(a)))) by {
            always_weaken(spec, lift_state(p), lift_state(a_to_p(a)));
        }
    }
    if forall |a: A| domain.contains(a) ==> spec.entails(always(lift_state(#[trigger] a_to_p(a)))) {
        assert forall |ex| #[trigger] spec.satisfied_by(ex) implies always(lift_state(p)).satisfied_by(ex) by {
            assert forall |i: nat| #[trigger] lift_state(p).satisfied_by(ex.suffix(i)) by {
                assert forall |a: A| domain.contains(a) implies #[trigger] a_to_p(a)(ex.suffix(i).head()) by {
                    entails_apply_ex(ex, spec, always(lift_state(a_to_p(a))));
                    always_unfold_ex(ex, lift_state(a_to_p(a)));
                }
            }
        }
    }
}

// A tla_forall over lifted state predicates is the lifted pointwise conjunction.
// pre:
//     forall a. a_to_temp(a) == lift_state(a_to_p(a))
//     forall s. p(s) <==> (forall a. a_to_p(a)(s))
// post:
//     (\A a. a_to_temp(a)) == p
pub proof fn tla_forall_lift_state_equality<T, A>(a_to_temp: spec_fn(A) -> TempPred<T>, a_to_p: spec_fn(A) -> StatePred<T>, p: StatePred<T>)
    requires
        forall |a: A| #[trigger] a_to_temp(a) == lift_state(a_to_p(a)),
        forall |s: T| #[trigger] p(s) <==> (forall |a: A| #[trigger] a_to_p(a)(s)),
    ensures tla_forall(a_to_temp) == lift_state(p),
{
    assert forall |ex| #[trigger] tla_forall(a_to_temp).satisfied_by(ex) implies lift_state(p).satisfied_by(ex) by {
        assert forall |a: A| #[trigger] a_to_p(a)(ex.head()) by {
            tla_forall_unfold_ex(ex, a_to_temp);
            assert(a_to_temp(a).satisfied_by(ex));
        }
    }
    assert forall |ex| #[trigger] lift_state(p).satisfied_by(ex) implies tla_forall(a_to_temp).satisfied_by(ex) by {
        assert forall |a: A| #[trigger] a_to_temp(a).satisfied_by(ex) by {
            assert(a_to_p(a)(ex.head()));
        }
    }
    temp_pred_equality(tla_forall(a_to_temp), lift_state(p));
}

// An action predicate that only asks a state predicate to hold in the current and the next state
// always holds iff the state predicate always holds.
// pre:
//     forall s, s'. a(s, s') <==> p(s) /\ p(s')
// post:
//     []a == []p
pub proof fn always_lift_action_equality<T>(a: ActionPred<T>, p: StatePred<T>)
    requires forall |s: T, s_prime: T| #[trigger] a(s, s_prime) <==> p(s) && p(s_prime),
    ensures always(lift_action(a)) == always(lift_state(p)),
{
    assert forall |ex| #[trigger] always(lift_state(p)).satisfied_by(ex) implies always(lift_action(a)).satisfied_by(ex) by {
        assert forall |i: nat| #[trigger] lift_action(a).satisfied_by(ex.suffix(i)) by {
            always_unfold_ex(ex, lift_state(p));
            assert(lift_state(p).satisfied_by(ex.suffix(i + 1)));
            assert(ex.suffix(i + 1).head() == ex.suffix(i).head_next());
        }
    }
    assert forall |ex| #[trigger] always(lift_action(a)).satisfied_by(ex) implies always(lift_state(p)).satisfied_by(ex) by {
        assert forall |i: nat| #[trigger] lift_state(p).satisfied_by(ex.suffix(i)) by {
            always_unfold_ex(ex, lift_action(a));
            assert(lift_action(a).satisfied_by(ex.suffix(i)));
        }
    }
    temp_pred_equality(always(lift_action(a)), always(lift_state(p)));
}

// If p entails that q eventually holds, then p leads to q.
// pre:
//     p |= <>q
// post:
//     spec |= p ~> q
pub proof fn entails_eventually_implies_leads_to<T>(spec: TempPred<T>, p: TempPred<T>, q: TempPred<T>)
    requires p.entails(eventually(q)),
    ensures spec.entails(p.leads_to(q)),
{
    valid_p_implies_always_p(p.implies(eventually(q)));
}

// A tla_exists over lifted state predicates is the lifted pointwise disjunction.
// pre:
//     forall a. a_to_temp(a) == lift_state(a_to_p(a))
//     forall s. p(s) <==> (exists a. a_to_p(a)(s))
// post:
//     (\E a. a_to_temp(a)) == p
pub proof fn tla_exists_lift_state_equality<T, A>(a_to_temp: spec_fn(A) -> TempPred<T>, a_to_p: spec_fn(A) -> StatePred<T>, p: StatePred<T>)
    requires
        forall |a: A| #[trigger] a_to_temp(a) == lift_state(a_to_p(a)),
        forall |s: T| #[trigger] p(s) <==> (exists |a: A| #[trigger] a_to_p(a)(s)),
    ensures tla_exists(a_to_temp) == lift_state(p),
{
    assert forall |ex| #[trigger] tla_exists(a_to_temp).satisfied_by(ex) implies lift_state(p).satisfied_by(ex) by {
        let a = choose |a: A| #[trigger] a_to_temp(a).satisfied_by(ex);
        assert(a_to_p(a)(ex.head()));
    }
    assert forall |ex| #[trigger] lift_state(p).satisfied_by(ex) implies tla_exists(a_to_temp).satisfied_by(ex) by {
        let a = choose |a: A| #[trigger] a_to_p(a)(ex.head());
        assert(a_to_temp(a).satisfied_by(ex));
    }
    temp_pred_equality(tla_exists(a_to_temp), lift_state(p));
}

// Invariants are preserved by refinement mappings.
// If f maps every behavior of (init_u, next_u) to a behavior of (init, next),
// then an invariant inv of (init, next) holds on the image of every behavior of (init_u, next_u).
// pre:
//     forall u. init_u(u) ==> init(f(u))
//     forall u, u'. next_u(u, u') ==> next(f(u), f(u'))
//     init /\ []next |= []inv
//     forall u. inv(f(u)) ==> inv_u(u)
//     spec |= init_u
//     spec |= []next_u
// post:
//     spec |= []inv_u
pub proof fn refinement_mapping_preserves_invariant<T, U>(
    spec: TempPred<U>, init_u: StatePred<U>, next_u: ActionPred<U>, inv_u: StatePred<U>,
    f: spec_fn(U) -> T, init: StatePred<T>, next: ActionPred<T>, inv: StatePred<T>
)
    requires
        forall |u: U| #[trigger] init_u(u) ==> init(f(u)),
        forall |u: U, u_prime: U| #[trigger] next_u(u, u_prime) ==> next(f(u), f(u_prime)),
        lift_state(init).and(always(lift_action(next))).entails(always(lift_state(inv))),
        forall |u: U| #[trigger] inv(f(u)) ==> inv_u(u),
        spec.entails(lift_state(init_u)),
        spec.entails(always(lift_action(next_u))),
    ensures spec.entails(always(lift_state(inv_u))),
{
    assert forall |ex: Execution<U>| #[trigger] spec.satisfied_by(ex) implies always(lift_state(inv_u)).satisfied_by(ex) by {
        let ex_t = Execution::<T> { nat_to_state: |i: nat| f((ex.nat_to_state)(i)) };
        implies_apply_ex(ex, spec, lift_state(init_u));
        implies_apply_ex(ex, spec, always(lift_action(next_u)));
        always_unfold_ex(ex, lift_action(next_u));
        assert forall |i: nat| #[trigger] lift_action(next).satisfied_by(ex_t.suffix(i)) by {
            assert(lift_action(next_u).satisfied_by(ex.suffix(i)));
        }
        implies_apply_ex(ex_t, lift_state(init).and(always(lift_action(next))), always(lift_state(inv)));
        always_unfold_ex(ex_t, lift_state(inv));
        assert forall |i: nat| #[trigger] lift_state(inv_u).satisfied_by(ex.suffix(i)) by {
            assert(lift_state(inv).satisfied_by(ex_t.suffix(i)));
        }
    }
}

spec fn history_variable_rec<T, U>(ex: Execution<T>, u0: spec_fn(T) -> U, step: spec_fn(U, T) -> U, i: nat) -> U
    decreases i,
{
    if i == 0 {
        u0((ex.nat_to_state)(0))
    } else {
        step(history_variable_rec(ex, u0, step, (i - 1) as nat), (ex.nat_to_state)(i))
    }
}

proof fn history_variable_rec_ex<T, U>(ex: Execution<T>, init: StatePred<T>, next: ActionPred<T>, next_u: ActionPred<U>, f: spec_fn(U) -> T, u0: spec_fn(T) -> U, step: spec_fn(U, T) -> U, i: nat)
    requires
        forall |s: T| #[trigger] init(s) ==> f(u0(s)) == s,
        forall |u: U, s_prime: T| #[trigger] next(f(u), s_prime) ==> next_u(u, step(u, s_prime)) && f(step(u, s_prime)) == s_prime,
        init((ex.nat_to_state)(0)),
        forall |j: nat| #[trigger] next((ex.nat_to_state)(j), (ex.nat_to_state)(j + 1)),
    ensures
        f(history_variable_rec(ex, u0, step, i)) == (ex.nat_to_state)(i),
        next_u(history_variable_rec(ex, u0, step, i), history_variable_rec(ex, u0, step, i + 1)),
    decreases i,
{
    if i == 0 {
        assert(history_variable_rec(ex, u0, step, 0) == u0((ex.nat_to_state)(0)));
    } else {
        let j = (i - 1) as nat;
        history_variable_rec_ex(ex, init, next, next_u, f, u0, step, j);
        assert(next((ex.nat_to_state)(j), (ex.nat_to_state)(j + 1)));
        assert(history_variable_rec(ex, u0, step, i) == step(history_variable_rec(ex, u0, step, j), (ex.nat_to_state)(i)));
    }
    assert(next((ex.nat_to_state)(i), (ex.nat_to_state)(i + 1)));
    assert(history_variable_rec(ex, u0, step, i + 1) == step(history_variable_rec(ex, u0, step, i), (ex.nat_to_state)(i + 1)));
}

// Invariants are preserved by adding a history (auxiliary) variable.
// If every behavior of (init, next) extends to a behavior of (init_u, next_u), by starting from u0(s)
// and taking step(u, s') along each transition, and f projects the extended state back,
// then an invariant inv_u of (init_u, next_u) gives an invariant inv of (init, next).
// pre:
//     forall s. init(s) ==> init_u(u0(s)) /\ f(u0(s)) == s
//     forall u, s'. next(f(u), s') ==> next_u(u, step(u, s')) /\ f(step(u, s')) == s'
//     init_u /\ []next_u |= []inv_u
//     forall u. inv_u(u) ==> inv(f(u))
//     spec |= init
//     spec |= []next
// post:
//     spec |= []inv
pub proof fn history_variable_preserves_invariant<T, U>(
    spec: TempPred<T>, init: StatePred<T>, next: ActionPred<T>, inv: StatePred<T>,
    f: spec_fn(U) -> T, u0: spec_fn(T) -> U, step: spec_fn(U, T) -> U,
    init_u: StatePred<U>, next_u: ActionPred<U>, inv_u: StatePred<U>
)
    requires
        forall |s: T| #[trigger] init(s) ==> init_u(u0(s)) && f(u0(s)) == s,
        forall |u: U, s_prime: T| #[trigger] next(f(u), s_prime) ==> next_u(u, step(u, s_prime)) && f(step(u, s_prime)) == s_prime,
        lift_state(init_u).and(always(lift_action(next_u))).entails(always(lift_state(inv_u))),
        forall |u: U| #[trigger] inv_u(u) ==> inv(f(u)),
        spec.entails(lift_state(init)),
        spec.entails(always(lift_action(next))),
    ensures spec.entails(always(lift_state(inv))),
{
    assert forall |ex: Execution<T>| #[trigger] spec.satisfied_by(ex) implies always(lift_state(inv)).satisfied_by(ex) by {
        let ex_u = Execution::<U> { nat_to_state: |i: nat| history_variable_rec(ex, u0, step, i) };
        implies_apply_ex(ex, spec, lift_state(init));
        implies_apply_ex(ex, spec, always(lift_action(next)));
        always_unfold_ex(ex, lift_action(next));
        assert forall |j: nat| #[trigger] next((ex.nat_to_state)(j), (ex.nat_to_state)(j + 1)) by {
            assert(lift_action(next).satisfied_by(ex.suffix(j)));
        }
        assert(lift_state(init_u).satisfied_by(ex_u));
        assert forall |i: nat| #[trigger] lift_action(next_u).satisfied_by(ex_u.suffix(i)) by {
            history_variable_rec_ex(ex, init, next, next_u, f, u0, step, i);
        }
        implies_apply_ex(ex_u, lift_state(init_u).and(always(lift_action(next_u))), always(lift_state(inv_u)));
        always_unfold_ex(ex_u, lift_state(inv_u));
        assert forall |i: nat| #[trigger] lift_state(inv).satisfied_by(ex.suffix(i)) by {
            assert(lift_state(inv_u).satisfied_by(ex_u.suffix(i)));
            history_variable_rec_ex(ex, init, next, next_u, f, u0, step, i);
        }
    }
}

// true_pred is the unit of conjunction.
// post:
//     true /\ p == p
pub broadcast proof fn true_pred_and_equality<T>(p: TempPred<T>)
    ensures #[trigger] true_pred::<T>().and(p) == p,
{
    temp_pred_equality(true_pred::<T>().and(p), p);
}

// post:
//     p /\ true == p
pub broadcast proof fn and_true_pred_equality<T>(p: TempPred<T>)
    ensures #[trigger] p.and(true_pred::<T>()) == p,
{
    temp_pred_equality(p.and(true_pred::<T>()), p);
}

// true /\ p == p == p /\ true
pub broadcast group group_tla_equality_rules {
    true_pred_and_equality,
    and_true_pred_equality,
}

// TLA Lemmas on coalesced operators. 
// lemmas that need a witness must still be called explicitly.
// They are grouped by the operator and are not used by default: `broadcast use group_tla_rules;`
// (or a single group) in the module or proof that needs them

// always: invariants and necessitation.
pub broadcast group group_tla_safety_rules {
    valid_implies_entails_always,
    valid_always_equality,
    always_lift_state_weaken,
    always_double_equality,
    always_and_equality,
    entails_preserved_by_always,
    always_to_always_later,
    always_implies_preserved_by_always,
}

// later: priming distributes over the boolean connectives and turns state predicates into primed ones.
pub broadcast group group_tla_later_rules {
    later_lift_state_equality,
    later_and_equality,
    later_or_equality,
    later_implies_equality,
    later_not_equality,
}

// stable.
pub broadcast group group_tla_stability_rules {
    stable_unfold,
    always_p_is_stable,
    stable_and,
    valid_p_is_stable,
    leads_to_is_stable,
}

// eventually, leads_to and weak_fairness.
pub broadcast group group_tla_liveness_rules {
    leads_to_unfold,
    weak_fairness_unfold,
    entails_implies_eventually,
    entails_implies_leads_to,
    always_implies_to_leads_to,
    leads_to_self,
    or_leads_to,
    leads_to_with_always,
    always_entails_leads_to_always,
    leads_to_always_and,
    leads_to_stable_and,
    always_leads_to_always_and,
}

// Boolean structure under entails.
pub broadcast group group_tla_entails_rules {
    entails_and,
    entails_and_across_specs,
    entails_implies,
    vacuous_implies,
}

// true_pred and false_pred.
pub broadcast group group_tla_constant_rules {
    false_entails_anything,
    false_implies_anything,
    false_leads_to_anything,
    true_leads_to_eventually_always_equality,
}

// tla_forall.
pub broadcast group group_tla_forall_rules {
    spec_entails_tla_forall,
    spec_entails_always_tla_forall_equality,
    always_implies_forall_intro,
}

// tla_exists.
pub broadcast group group_tla_exists_rules {
    tla_exists_and_equality,
    tla_exists_or_equality,
    leads_to_exists_intro,
    leads_to_exists_pointwise,
}

// Usage: broadcast use group_tla_rules; (or one of the groups above)
pub broadcast group group_tla_rules {
    group_tla_safety_rules,
    group_tla_later_rules,
    group_tla_stability_rules,
    group_tla_liveness_rules,
    group_tla_entails_rules,
    group_tla_constant_rules,
    group_tla_forall_rules,
    group_tla_exists_rules,
}

}
