import Proofs.Upper.BoostPorts.Rows

namespace VASS.Ordinary.Raw.Boost

open Chain Linear Journey
variable {d M R P Q D n : ℕ}
    {x y : Config d} {i j l : Fin d} {s : Stocking d}
    {J : Journey d} {f g : Row d} {b : ℤ} {A : Model d}

variable {v : Vars A → ℕ}

theorem first_old (h : A.input A.old = (boost J.start i n).stock) (j : Fin d) :
    Linear.read (row A i (.inr (.inl j))) (wrap A J i n).old = 0 := by
  rw [first _ J.start]
  change ((boost J.start i n).stock j : ℤ) - A.input A.old j = 0
  rw [h,sub_self]

theorem last_old (h : A.output A.old = (boost J.finish i n).stock) (j : Fin d) :
    Linear.read (row A i (.inr (.inr j))) (wrap A J i n).old = 0 := by
  rw [last _ J.finish]
  change ((boost J.finish i n).stock j : ℤ) - A.output A.old j = 0
  rw [h,sub_self]

theorem extract (h : A.Local (boost J.start i n).stock (boost J.finish i n).stock P R)
    (hv : (wrap A J i n).Same v) :
    A.Same (v ∘ Sum.inl) ∧
    (boost (atStock J.start (left v)) i (slack v)).stock = A.input (v ∘ Sum.inl) ∧
    (boost (atStock J.finish (right v)) i (slack v)).stock = A.output (v ∘ Sum.inl) := by
  have hh (k) : Linear.read (row A i k) v =
      Linear.read (row A i k) (wrap A J i n).old := hv k
  refine ⟨fun k => ?_,funext fun j => ?_,funext fun j => ?_⟩
  · rw [← usual (i := i),hh,usual]
    rfl
  · have he := hh (.inr (.inl j))
    rw [first _ J.start,first_old (J := J) h.start] at he
    exact Int.ofNat_inj.mp (sub_eq_zero.mp he)
  · have he := hh (.inr (.inr j))
    rw [last _ J.finish,last_old (J := J) h.finish] at he
    exact Int.ofNat_inj.mp (sub_eq_zero.mp he)

theorem restore (h : A.Realizes (inflate J i n) P R)
    (hv : (wrap A J i n).Same v) (hb : Bounded (portLimit R) v) :
    ∃ w, Run J.graph (boost (atStock J.start (left v)) i (slack v)) w
      (boost (atStock J.finish (right v)) i (slack v)) := by
  obtain ⟨he,h₁,h₂⟩ := extract h.1 hv
  obtain ⟨w,hw⟩ := h.2 _ he (fun k => hb (.inl k))
  rw [← h₁,← h₂] at hw
  exact ⟨w,hw⟩

end VASS.Ordinary.Raw.Boost
