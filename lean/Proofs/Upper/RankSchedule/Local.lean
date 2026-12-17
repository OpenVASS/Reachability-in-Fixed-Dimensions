import Proofs.Upper.RankSchedule.Count

/-! Local continuations are enough. Among the finitely many numerical
answers to provisional questions one can use the largest, because it
too is an answer from the lower estimate on the same input. -/

namespace VASS.Budget

variable {T : Requests} {R : Estimate} {P : ℕ → Prop} {f : ℕ → ℕ} {n x : ℕ}

structure Pays (T : Requests) (R : Estimate) : Prop where
  total : ∀ x, ∃ y, R x y
  answer : ∀ x P, T x P → ∃ y, R x y ∧ P y

private theorem batch (h : Pays T R) {m : ℕ}
    (Q : Fin m → ℕ → Prop) (hs : ∀ i, T x (Q i)) :
    ∃ z, R x z ∧ ∀ i, ∃ y ≤ z, Q i y := by
  induction m with
  | zero =>
    obtain ⟨z,hz⟩ := h.total x
    exact ⟨z,hz,fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨v,hv,av⟩ := h.answer _ _ (hs 0)
    obtain ⟨w,hw,aw⟩ := ih (fun i => Q i.succ) (fun i => hs i.succ)
    refine ⟨max v w,?_,?_⟩
    · rcases le_total v w with e | e
      · rwa [max_eq_right e]
      · rwa [max_eq_left e]
    · intro i
      refine Fin.cases ⟨v,le_max_left _ _,av⟩ ?_ i
      intro j
      obtain ⟨y,hy,ay⟩ := aw j
      exact ⟨y,hy.trans (le_max_right _ _),ay⟩

theorem Pays.simultaneous (h : Pays T R) (e : Simultaneous T x P) :
    ∃ y, R x y ∧ P y := by
  obtain ⟨_,Q,hs,hp⟩ := e
  obtain ⟨z,hz,ha⟩ := batch h Q hs
  exact ⟨z,hz,hp z ha⟩

theorem Schedule.run (s : Schedule T f n x P) (h : Pays T R) :
    ∃ y, loops (round f R) n x y ∧ P y := by
  obtain ⟨live,start,next⟩ := s
  have visit : ∀ m p a, Counter.Fits p n → p.code n < m → live p a →
      ∃ y, Rounds (round f R) m a y ∧ P y := by
    intro m
    induction m with
    | zero => exact fun _ _ _ hm _ => False.elim (Nat.not_lt_zero _ hm)
    | succ m ih =>
      intro p a hp hm ha
      obtain ⟨u,hu,Q,hQ,k⟩ := next p a hp ha
      obtain ⟨v,hv,av⟩ := h.simultaneous hQ
      obtain ⟨z,hz,r⟩ := k v av
      have step : round f R a z := ⟨u,v,hu,hv,hz⟩
      rcases r with done | ⟨q,hq,fit,rest⟩
      · exact ⟨z,.step step .done,done⟩
      · have he := (hq.lt fit).trans_le (Nat.le_of_lt_succ hm)
        obtain ⟨y,path,hy⟩ := ih q z fit he rest
        exact ⟨y,.step step path,hy⟩
  rcases start with done | ⟨p,hp,hx⟩
  · exact ⟨x,.done,done⟩
  · obtain ⟨y,hy,yes⟩ := visit _ p x hp hp.bound hx
    exact ⟨y,hy.nested,yes⟩

end VASS.Budget
