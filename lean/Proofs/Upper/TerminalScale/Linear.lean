import Proofs.Upper.TerminalScale.Size

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel

variable {d h l s k K a b c M N P R W S Q T D E m : ℕ}

namespace Resources

theorem raise {u v : ℕ} (h : u ≤ v) : u ≤ v*(1+E) :=
  h.trans (Nat.le_mul_of_pos_right _ (by omega))

theorem add {u v a b : ℕ} (h : u ≤ a*(1+E)) (g : v ≤ b*(1+E)) :
    u+v ≤ (a+b)*(1+E) := by rw [add_mul];exact Nat.add_le_add h g

theorem mul {u v a b : ℕ} (h : u ≤ a) (g : v ≤ b*(1+E)) :
    u*v ≤ a*b*(1+E) := by rw [Nat.mul_assoc];exact Nat.mul_le_mul h g

theorem charge : E ≤ 1*(1+E) := by omega

theorem error_factor : Panel.error M E ≤ Panel.error M 1 * (1+E) :=
  add (add charge (raise le_rfl)) charge

theorem prices (hd : d ≤ M) (hl : l ≤ M) :
    Panel.limit d l M R E ≤ Panel.limit M M M R 1 * (1+E) := by
  let b := Assembly.coeff (Panel.room M)
  have e := add (raise (le_refl (Assembly.rhs R (Panel.room M)))) (error_factor (E := E) (M := M))
  exact add (mul le_rfl e) (mul le_rfl (add e
    (mul (Nat.mul_le_mul (Nat.add_le_add_right hl 1) (Nat.mul_le_mul_right b hd)) e)))

theorem storage (hd : d ≤ M) (hl : l ≤ M) (hm : m ≤ 2^M) :
    Panel.boxSize d l M R E m ≤ Panel.boxSize M M M R 1 (2^M) * (1+E) := by
  have hh := prices (R := R) (E := E) hd hl
  exact add (add (add hh (mul hd (mul le_rfl charge))) hh)
    (raise (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm (Nat.mul_le_mul_right _ hd))))

variable (A : Resources)

def total :=
  A.M + A.R + A.W + A.S + A.Q + A.T + A.N +
    A.height + Lineup.markLimit A.M A.R + Lineup.priceLimit A.M +
    Lineup.lengthBound A.M A.M A.N A.S A.T +
    Panel.limit A.M A.M A.M A.R 1 + Panel.boxSize A.M A.M A.M A.R 1 (2^A.M)

theorem valid (h : s ≤ A.M) (hw : elementary c (s+s+s) ≤ A.W) (he : A.W ≤ 2^A.M)
    (hn : 0 < A.N) (hp : Lineup.threshold A.M ≤ P) (hs : Scale P A.R A.W A.S A.Q A.T)
    (hk : A.total ≤ K) : A.Valid s c K := by
  unfold total at hk
  refine ⟨h,hw,he,hn,⟨P,hp,hs⟩,by omega,by omega,by omega,by omega,?_,?_,?_⟩
  · intro i hi
    apply le_trans _ (show Lineup.lengthBound A.M A.M A.N A.S A.T ≤ K by omega)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hi _)
  · intro d hd l hl E
    exact (prices hd hl).trans (Nat.mul_le_mul_right _ (by omega))
  · intro d hd l hl E m hm
    exact (storage hd hl hm).trans (Nat.mul_le_mul_right _ (by omega))

end Resources
end VASS.Ordinary.Raw.Terminal
