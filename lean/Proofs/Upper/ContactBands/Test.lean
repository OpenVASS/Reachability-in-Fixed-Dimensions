import Proofs.Upper.ContactBands.Compose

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

/-- The labels and their pool guarantee are fixed at the lower scale.
The actual peak requests can still be chosen later. -/
def Permits (W F : Finset (Fin d)) (m : Fin n → Stock d) (a : Fin n → ℝ)
    (score : ℕ → Fin d → ℕ) (P : ℕ → ℕ → Fin n → Stock d → Prop)
    (τ : Fin n → Fin V) (X r : ℕ) :=
  ∀ u v, u < v → v.val < r → τ u = τ v →
    ∀ Y, Earlier score W F v Y →
    ∀ θ : ℝ, 0 < θ → P X Y v (θ • chord m a (u.val+1) (v.val+1))

def Restart (W F : Finset (Fin d)) (m : Fin n → Stock d) (a : Fin n → ℝ)
    (score : ℕ → Fin d → ℕ) (P : ℕ → ℕ → Fin n → Stock d → Prop)
    (U R : ℕ → ℕ) (A r E : ℕ) :=
  ∀ i ∈ W \ F, ∀ v ≤ r, ∀ b ≥ A, score v i ≤ R b →
    ∀ l ≤ v, Pays m a P U R b l v E

theorem bisect (d b c z : ℕ) (hw : b + Scan.width d (z+1) ≤ c) :
    b + Scan.width d z + Scan.width d z ≤ c := by
  have h : Scan.width d z * 2 ≤ Scan.width d (z+1) := by
    unfold Scan.width
    rw [pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

theorem PoolCut.nest (hc : PoolCut m a τ l r j u v k) :
    l ≤ j.val+1 ∧ j.val+1 ≤ v.val ∧ v.val+1 ≤ k.val+1 ∧ k.val+1 ≤ r :=
  ⟨hc.first.trans (Nat.le_succ _),Nat.succ_le_of_lt
    (lt_of_le_of_lt (Fin.le_def.mp hc.left) (Fin.lt_def.mp hc.inside)),
    Nat.succ_le_succ hc.right,hc.last.le⟩

theorem PoolCut.test (hc : PoolCut m a τ l r j u v k)
    (h : Labels W m score U P) (hm : Monotone R)
    (hp : Permits W F m a score P τ (R A) r)
    (hr : Restart W F m a score P U R A r E)
    (ht : Pays m a P U R A (v.val+1) (k.val+1) B) :
    Pays m a P U R A (j.val+1) (k.val+1) (E+B+1) := by
  intro b c z hb hw
  let y := b + Scan.width d (E+B+z)
  rw [show E+B+1+z = E+B+z+1 by omega] at hw
  have hy : y + Scan.width d (E+B+z) ≤ c := bisect d _ _ _ hw
  have hby : b ≤ y := Nat.le_add_right ..
  obtain ⟨_,hj,hv,hk⟩ := hc.nest
  by_cases he : Earlier score W F v (R y)
  · have hn : b + Scan.width d z ≤ y :=
      Nat.add_le_add le_rfl (Scan.width_mono d (Nat.le_add_left ..))
    obtain ⟨θ,hθ,hq⟩ := hc.multiple
    have hl := hp u v hc.inside (hv.trans hk) hc.same _ he θ hθ
    rw [← hq] at hl
    refine ⟨b,y,⟨le_rfl,(Nat.le_add_right ..).trans hy,hn⟩,1,
      .pool hj hv (h.relax (hm hb) le_rfl hl),?_⟩
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  unfold Earlier at he
  push Not at he
  obtain ⟨i,hi,h₁⟩ := he
  have hu := hr i hi _ (hv.trans hk) y (hb.trans hby) h₁.le _ (hj.trans (Nat.le_succ _))
  have hs := hu.joint (ht.advance (hb.trans hby)) (hj.trans (Nat.le_succ _)) hv h hm
  obtain ⟨x,y',⟨hx,hc',hxy⟩,N,hh,hN⟩ := hs y c z le_rfl hy
  exact ⟨x,y',⟨hby.trans hx,hc',hxy⟩,N,hh,hN.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩

end StockPath
end VASS.Ordinary.Raw.Terminal
