import Proofs.Upper.Residual.Mixture

namespace VASS.Ordinary.Travel.Pricing

open Matrix

variable {d L H T M R m n q r k B : ℕ} {I J : Type}
  {Q : Query d J} {A : I → Arc d → ℤ} {p : I → ℝ} {σ b : ℝ}
  {u v w y z t : List (Arc d)} {bs zs : List (List (Arc d))}

theorem Query.accepts.empty (hw : Q.accepts w) : Q.accepts [] :=
  ⟨Return.empty _ _ hw.1.legal.start,fun _ => le_rfl⟩

theorem Query.accepts.first (hw : Q.accepts Q.word) : Q.substitute 1 Q.word := by
  apply substitute_iff.mpr
  rw [copies_succ,copies_zero,List.append_nil]
  exact ⟨hw,.refl _⟩

theorem TestFloor.offset [Fintype I] (h : TestFloor Q A p σ b R) (hr : 1 ≤ R)
    (hw : Q.accepts w) : 0 ≤ σ := by
  have he := h 1 le_rfl hr [] (substitute_iff.mpr ⟨hw.empty,List.nil_subperm⟩)
  simpa [reserve,value] using he

theorem residual : Residual := by
  intro d I J iI iJ Q A p σ b R L H r m q w bs zs hf hm hw hg hq hi hz hR
  have hqm : 1 ≤ q*m := Nat.mul_pos hq hm
  have hx := hf _ hqm ((le_testPower ..).trans hR) _ (hw.repeat q)
  obtain ⟨y,hy,hp⟩ := hg.substitute hw hq hi hz r
  have h := hf _ (testPower_pos hqm) hR y hy
  rw [reserve_perm _ _ _ _ _ hp,testPower,reserve_mixture] at h
  have e := cancel_buffer (Nat.one_le_cast.mpr (buffer_pos ..)) hx h
  rwa [reserve_copies,← mul_assoc] at e

end VASS.Ordinary.Travel.Pricing
