; Abstract unsigned 64-bit execution fuel and recursion admission.
; These are transition lemmas, not compiler/runtime refinement proofs.
; Expected ordered answers: unsat sat sat unsat sat.
(set-logic QF_BV)
(declare-const remaining (_ BitVec 64))
(declare-const cost (_ BitVec 64))
(declare-const depth (_ BitVec 64))
(declare-const limit (_ BitVec 64))
(define-fun next () (_ BitVec 64) (bvsub remaining cost))
(define-fun pushed () (_ BitVec 64) (bvadd depth (_ bv1 64)))
; Positive admitted cost strictly decreases fuel without unsigned wrap.
(push)
(assert (bvugt cost (_ bv0 64)))
(assert (bvule cost remaining))
(assert (bvuge next remaining))
(check-sat)
(pop)
; Negative control: zero cost can fail to make progress.
(push)
(assert (= cost (_ bv0 64)))
(assert (bvuge next remaining))
(check-sat)
(pop)
; Negative control: over-budget subtraction wraps.
(push)
(assert (bvugt cost remaining))
(assert (bvugt next remaining))
(check-sat)
(pop)
; Admission strictly below limit cannot wrap or exceed the limit.
(push)
(assert (bvult depth limit))
(assert (or (bvule pushed depth) (bvugt pushed limit)))
(check-sat)
(pop)
; Negative control: at the maximum representable limit, unchecked push wraps.
(push)
(assert (= depth #xffffffffffffffff))
(assert (= depth limit))
(assert (bvule pushed depth))
(check-sat)
(pop)
