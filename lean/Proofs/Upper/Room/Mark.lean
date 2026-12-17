import Proofs.Upper.LinearMargin.Extra

namespace VASS.Ordinary.Raw.Chain.Model

open Linear

variable {d B R T t : ℕ} {J : Journey d} {A : Model d}

/-- Retain just the minimum required reading at each originally large variable. -/
theorem mark (h : A.Valid (.visit J) B T) (ht : 0 < t)
    (hT : t*B ≤ T) (hs : portLimit R ≤ t*t) (hm : t*B ≤ 2^R) :
    ∃ F : Model d, F.Realizes J (B+B) R := by
  classical
  let b : A.X → ℤ := fun i => if T ≤ A.old i then (t*B : ℕ) else 0
  let U : A.X → A.X → ℤ := one
  have hn : Fintype.card A.X ≤ 5*B := by simpa [size] using h.cols
  have hl : A.Local J.start.stock J.finish.stock B R :=
    ⟨hn,by simpa [size] using h.rows,fun j i => (h.coeff j i).trans (Gap.exp _),
      fun j => (h.rhs j).trans ((Nat.le_add_left ..).trans (Gap.exp _)),h.start,h.finish⟩
  have he : ∀ i, b i ≤ Linear.read (U i) A.old := by
    intro i
    rw [show U = one from rfl,read_one]
    unfold b
    split <;> omega
  have hb (i) : (b i).natAbs ≤ 2^(R+B) := by
    apply le_trans _ (Gap.exp_mono (Nat.le_add_right R B))
    unfold b
    split <;> omega
  refine ⟨A.impose U b,hl.impose he hn (fun i j => one_fits _ _ (Nat.pow_pos (by decide))) hb,?_⟩
  intro v hv hv'
  obtain ⟨hh,hv''⟩ := impose_sound he hv
  have hd : A.Large B T t (v ∘ Sum.inl) := by
    intro i hi
    have ha := hv'' i
    rw [show U = one from rfl,read_one,show b i = (t*B : ℕ) by simp [b,hi]] at ha
    exact Int.ofNat_le.mp ha
  obtain ⟨w,hw,_⟩ := h.restore _ _ ht hh (fun i => (hv' (.inl i)).trans hs) hd
  exact ⟨w,hw⟩

end VASS.Ordinary.Raw.Chain.Model
