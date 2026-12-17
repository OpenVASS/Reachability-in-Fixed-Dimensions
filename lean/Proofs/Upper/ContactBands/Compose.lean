import Statements.ContactBands
import Proofs.Upper.ContactSelection.Tree

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping Linear.Selection Finset

namespace StockPath

variable {d n l p r s : ℕ} {m : Fin n → Stock d} {a b c f : Fin n → ℝ}
  {J : Finset (Fin d)} {α : Stock d} {i : Fin d} {k : Fin n} {x y t : ℝ}
variable {j u v : Fin n} {H : Space d}
variable {V E N B M : ℕ} {τ : Fin n → Fin V} {I : Finset (Fin d)}
variable {X Y A C z q g o t₀ t₁ : ℕ} {F W : Finset (Fin d)}
    {U R : ℕ → ℕ} {score : ℕ → Fin d → ℕ}
    {P : ℕ → ℕ → Fin n → Stock d → Prop}

theorem Pick.relax (hp : Pick m a (P X Y) l r N) (h : Labels W m score U P)
    (hx : X ≤ A) (hy : C ≤ Y) : Pick m a (P A C) l r N := by
  induction hp with
  | direct hd => exact .direct fun k hk => h.relax hx hy (hd k hk)
  | pool hl hr ht => exact .pool hl hr (h.relax hx hy ht)
  | join hl hr _ _ h₁ h₂ => exact .join hl hr h₁ h₂

theorem leaf_mono (d : ℕ) (h : X ≤ Y) : leafSize d X ≤ leafSize d Y :=
  Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_left _ h)))

def Pays (m : Fin n → Stock d) (a : Fin n → ℝ) (P : ℕ → ℕ → Fin n → Stock d → Prop)
    (U R : ℕ → ℕ) (A l r B : ℕ) :=
  ∀ b c z, A ≤ b → b + Scan.width d (B+z) ≤ c →
    ∃ x y, WindowLeft d b c z x y ∧
    ∃ N, Pick m a (P (R x) (R y)) l r N ∧ N ≤ B * leafSize d (U (R x))

namespace Pays

theorem enlarge (hs : Pays m a P U R A l r B) (hb : B ≤ C) : Pays m a P U R A l r C := by
  intro x y z hx hy
  have h := Scan.width_mono d (Nat.add_le_add hb (le_refl z))
  obtain ⟨u,v,hw,N,hn,ht⟩ := hs x y z hx ((Nat.add_le_add (le_refl x) h).trans hy)
  exact ⟨u,v,hw,N,hn,ht.trans (Nat.mul_le_mul_right _ hb)⟩

theorem advance (hs : Pays m a P U R A l r B) (hb : A ≤ C) : Pays m a P U R C l r B :=
  fun x y z hx => hs x y z (hb.trans hx)

theorem joint (hs : Pays m a P U R A l p B) (ht : Pays m a P U R A p r C)
    (hl : l ≤ p) (hr : p ≤ r) (h : Labels W m score U P) (hm : Monotone R) :
    Pays m a P U R A l r (B+C) := by
  intro b c z hb hw
  rw [add_assoc B] at hw
  obtain ⟨x,y,⟨hx,hy,hxy⟩,N,hn,he⟩ := hs _ _ _ hb hw
  obtain ⟨x',y',⟨hx',hy',hx'y'⟩,M,hg,hf⟩ := ht _ _ _ (hb.trans hx) hxy
  refine ⟨x',y',⟨hx.trans hx',hy'.trans hy,hx'y'⟩,N+M,
    .join hl hr (hn.relax h (hm hx') (hm hy')) hg,?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add (he.trans (Nat.mul_le_mul_left _ (leaf_mono _ (h.visits (hm hx'))))) hf

theorem easy (h : Labels W m score U P) (hm : Monotone R) (ha : ∀ k, 0 ≤ a k)
    (he : (active a l r).card ≤ (J.card * U (R A)+1)*(2*d)) :
    Pays m a P U R A l r 1 := by
  intro b c z hb hw
  refine ⟨b,c,⟨le_rfl,le_rfl,(Nat.add_le_add (le_refl b)
    (Scan.width_mono d (Nat.le_add_left z 1))).trans hw⟩,_,
    .direct (fun k _ => h.direct _ _ _ _ (ha k)),?_⟩
  rw [one_mul]
  have hd : J.card ≤ d := by simpa using Finset.card_le_univ J
  have ht := Nat.mul_le_mul hd (h.visits (hm hb))
  exact he.trans ((Nat.mul_le_mul_right _ (Nat.succ_le_succ ht)).trans (Nat.le_succ _))

end Pays

end StockPath
end VASS.Ordinary.Raw.Terminal
