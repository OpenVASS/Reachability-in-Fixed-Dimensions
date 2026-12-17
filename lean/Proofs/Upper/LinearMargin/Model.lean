import Proofs.Upper.LinearMargin.Code

namespace VASS.Ordinary.Raw.Interior

open Chain Reversible Rounding Linear

variable {d k b m q D M L N B R H U Z : ℕ} {J : Journey d} {G : List (Arc d)}
    {I : Type} [Fintype I] {C : I → List (Arc d)} {n r : I → ℕ}
    {p : Raw.Price d} {P : Sheet d} {x y : Stocking d}

theorem extract {n : Fin P.count → ℕ} (he : P.Equations x y n)
    (hr : Ratios k b U q n) (v : (code P x y n q k b U).X → ℕ)
    (hv : (code P x y n q k b U).Same v) :
    ∃ r m, Ratios k b U r m ∧ P.Equations
      ((code P x y n q k b U).input v) ((code P x y n q k b U).output v) m := by
  let A := (Local.code P x y n).extra (fun _ : Unit => q)
  have h₁ : ∀ i, rhs P b i ≤ Linear.read (matrix P k U i) A.old :=
    (check A.old).mpr hr
  obtain ⟨hs,hh⟩ := Model.impose_sound (A := A) h₁ hv
  have h₂ := Model.extra_sound (A := Local.code P x y n) (z := fun _ : Unit => q) hs
  exact ⟨_,_,(check _).mp hh,Local.extract he h₂⟩

def size (k b U : ℕ) := k+Raw.norm (clipped b)+1+1+costRows k b U

theorem realize (s : Schedule J k b) {n : Fin s.count → ℕ}
    (hd : d ≤ k) (hn : Balance s.cycles s.path J.start J.finish n)
    (hr : Ratios k b U q n) (hb : U*k ≤ b) :
    ∃ A : Model d, ∀ R, A.Realizes J (size k b U) R := by
  let B := k+Raw.norm (clipped b)+1
  have h₁ : 0 < B := Nat.succ_pos _
  have h₂ : d ≤ B := by unfold B;omega
  have h₃ : s.data.Size B := s.valid (by unfold B;omega)
  have he := s.holds hn
  refine ⟨code s.data J.start.stock J.finish.stock n q k b U,fun R => ⟨shape h₁ h₂ s.number h₃ he hr R,?_⟩⟩
  intro v hv _
  obtain ⟨r,m,hm,hv'⟩ := extract he hr v hv
  obtain ⟨w,hw,_⟩ := s.restore _ _ m hv' hm.pos (hm.enough s.single hb)
  exact ⟨w,hw⟩

end VASS.Ordinary.Raw.Interior
