; Abstract mailbox rank: pending sender attempts p, queue length q,
; close bit c and retirement bit r (0=not yet, 1=done).
; Expected results: unsat unsat unsat unsat unsat sat.
(set-logic QF_LIA)
(declare-const p Int)
(declare-const q Int)
(declare-const c Int)
(declare-const r Int)
(declare-const cap Int)
(assert (and (>= p 0) (>= q 0) (> cap 0) (<= q cap) (<= 0 c) (<= c 1) (<= 0 r) (<= r 1)))
(define-fun rank ((pp Int) (qq Int) (cc Int) (rr Int)) Int (+ (* 2 pp) qq (- 1 cc) (- 1 rr)))
(define-fun before () Int (rank p q c r))
; admitted send, consumes attempt and adds queued message
(push)
(assert (and (> p 0) (< q cap) (= c 0) (= r 0)))
(assert (>= (rank (- p 1) (+ q 1) c r) before))
(check-sat)
(pop)
; rejected send after close, consumes attempt
(push)
(assert (and (> p 0) (= c 1)))
(assert (>= (rank (- p 1) q c r) before))
(check-sat)
(pop)
; close
(push)
(assert (= c 0))
(assert (>= (rank p q 1 r) before))
(check-sat)
(pop)
; deliver
(push)
(assert (and (> q 0) (= r 0)))
(assert (>= (rank p (- q 1) c r) before))
(check-sat)
(pop)
; retire
(push)
(assert (and (= c 1) (= q 0) (= r 0)))
(assert (>= (rank p q c 1) before))
(check-sat)
(pop)
; negative control: duplicate eligibility leaves the queued message in place
(push)
(assert (and (> q 0) (= r 0)))
(assert (>= (rank p q c r) before))
(check-sat)
(pop)
