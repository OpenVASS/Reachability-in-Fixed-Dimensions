import Statements.Factors
import Proofs.Upper.Reward.Theorem

namespace VASS.Ordinary.Raw.Reward.Range

open Chain Travel Journey
variable {d L M N B D E F K T X R H p q r b : ℕ} {J : Journey d}
    {G W w u v c f g : List (Arc d)} {i j k l : Fin d} {π : Raw.Price d}
    {x y z a : Config d} {σ : ℤ}

section
variable {α : Type} [DecidableEq α] {key : Config d → α} {S : Finset α}

def InSet (G : List (Arc d)) (key : Config d → α) (S : Finset α) (x : Config d)
    (w : List (Arc d)) :=
  ∀ u v z, w = u ++ v → Run G x u z → key z ∈ S

/-- A return to a key can only lose reward. Either charge the first
edge to a key that never appears again, or skip to its next occurrence. -/
theorem finite_gain (hv : BoundUpdates G L) (hσ : σ.natAbs = 1)
    (hn : ∀ {a b : Config d} {v}, Run G a v b → key a = key b → gain k σ v ≤ 0)
    (hw : Run G x w y) (hs : InSet G key S x w) :
    gain k σ w ≤ (S.card*L : ℕ) := by
  generalize heq : w.length = n
  induction n using Nat.strong_induction_on generalizing S x w
  rename_i n ih
  cases hw with
  | nil => simp [gain];positivity
  | @cons x z y e w he hf hw =>
    have hx : key x ∈ S := hs [] _ x rfl (.nil _)
    by_cases hm : ∃ u v a, w = u ++ v ∧ Run G z u a ∧ key x = key a
    · obtain ⟨u,v,a,rfl,hu,h⟩ := hm
      have ha := hn (.cons he hf hu) h
      have hb : InSet G key S a v := by
        rintro f g b rfl h'
        exact hs (e::u++f) g b (by simp) (.cons he hf (hu.append h'))
      have hv' := ih v.length (by simp at heq;omega) (hw.cut_unique hu) hb rfl
      rw [← List.cons_append,gain_append]
      omega
    · have hb : InSet G key (S.erase (key x)) z w := by
        intro u v a h ha
        refine Finset.mem_erase.mpr ⟨fun g => hm ⟨u,v,a,h,ha,g.symm⟩,?_⟩
        exact hs (e::u) v a (by simp [h]) (.cons he hf ha)
      have hv' := ih w.length (by simp at heq;omega) hw hb rfl
      have he' : (gain k σ [e]).natAbs ≤ L := by
        rw [gain_abs hσ]
        simpa [effect] using hv e he k
      have hsize : S.card*L = (S.erase (key x)).card*L+L := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Finset.card_erase_add_one hx]
      rw [show e::w = [e] ++ w by rfl,gain_append,hsize]
      omega

end

def key (π : Raw.Price d) (i : Fin d) (x : Config d) := (x.pc,x.stock i,π.level x)

theorem no_return (hp : π.Proper G) (hn : ¬ Repeatable (unpaid π G) i k σ)
    (hw : Run G x w y) (he : key π i x = key π i y) : gain k σ w ≤ 0 := by
  simp only [key,Prod.mk.injEq] at he
  obtain ⟨hpc,hi,hπ⟩ := he
  have h₀ : π.potential y.pc = cost π.row w + π.potential x.pc := by
    rw [Price.level,Price.level,hw.cost_eq] at hπ
    omega
  have hs := zero_walk hp hw.walk h₀
  rw [← hpc] at hs
  have hv : effect w i = 0 := by have := hw.effect_eq i;omega
  exact le_of_not_gt fun e => hn ⟨_,_,hs,hv,e⟩

def charge (L B r : ℕ) := (L+1)*((B+1)*(r+1))*L

theorem gain_le (hl : G.length ≤ L) (hv : BoundUpdates G L) (hp : π.Proper G)
    (hσ : σ.natAbs = 1) (hn : ¬ Repeatable (unpaid π G) i k σ)
    (hw : Run G x w y) (hi : Limited G x w i B) (hr : π.total x y ≤ r) :
    gain k σ w ≤ (charge L B r : ℤ) := by
  let P := insert y.pc (G.map Arc.src).toFinset
  let D := (Finset.range (r+1)).image (fun t : ℕ => π.level x + (t : ℤ))
  let S := P ×ˢ (Finset.range (B+1) ×ˢ D)
  have hS : InSet G (key π i) S x w := by
    intro u v a he hu
    have hh : Run G a v y := (he ▸ hw : Run G x (u++v) y).cut_unique hu
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hi _ _ _ he hu)),?_⟩⟩
    · change a.pc ∈ P
      cases hh with
      | nil => exact Finset.mem_insert_self ..
      | @cons _ _ _ e _ ha hf _ =>
        exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e,ha,hf.1.symm⟩))
    · apply Finset.mem_image.mpr
      have h₁ := hp.total_eq hu
      have h₂ := hp.total_eq hw
      have h₃ := hp.mono hh
      exact ⟨π.total x a,Finset.mem_range.mpr (by omega),show π.level x + _ = π.level a by omega⟩
  have hP : P.card ≤ L+1 :=
    (Finset.card_insert_le ..).trans (Nat.succ_le_succ ((List.toFinset_card_le _).trans
      (by rw [List.length_map];exact hl)))
  have hD : D.card ≤ r+1 := Finset.card_image_le.trans (by rw [Finset.card_range])
  refine (finite_gain hv hσ (fun h => no_return hp hn h) hw hS).trans (Int.ofNat_le.mpr ?_)
  unfold S charge
  rw [Finset.card_product,Finset.card_product,Finset.card_range]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hP (Nat.mul_le_mul_left _ hD))

end VASS.Ordinary.Raw.Reward.Range
