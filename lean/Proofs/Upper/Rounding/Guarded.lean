import Proofs.Upper.Rounding.Floors
import Proofs.Upper.Rounding.Margin

/-! Executions of all the prefixes consisting of completed tours.
Only the next batch needs to be paid out of the stock at a cut. -/

namespace VASS.Ordinary.Rounding

variable {d p V : ℕ} {I : Type} [Fintype I] {G T W : List (Arc d)}
    {C : I → List (Arc d)} {n : I → ℕ} {x y : Config d}

theorem cut_credit (hp : 0 < p) (hw : Walk G x.pc W y.pc)
    (hc : ∀ i, SimpleCycle G (C i))
    (hb : ∀ a ∈ G, ∀ j, (a.change j).natAbs ≤ V)
    (he : ∀ j, (y.stock j : ℤ) = x.stock j + (p : ℤ)*effect T j + volume C n j + effect W j)
    (hg : ∀ j, Floor G x j ∨ reserve V p T W C n ≤ min (x.stock j) (y.stock j))
    {k : ℕ} (hk : k ≤ p) {z : Config d} {u : List (Arc d)} (hu : Run G x u z)
    (hz : ∀ j, (z.stock j : ℤ) = atCut x T C n p k j) (j : Fin d) :
    Floor G z j ∨ credit V p T W C n ≤ z.stock j := by
  rcases hg j with hf | hf
  · exact .inl (hf.next hu)
  · right
    have e := margin hp hk hw hc hb j (he j) hf
    rw [← hz] at e
    exact_mod_cast e

theorem completed (hp : 0 < p) (ht : Tour G x.pc T) (hw : Walk G x.pc W y.pc)
    (hc : ∀ i, SimpleCycle G (C i))
    (hb : ∀ a ∈ G, ∀ j, (a.change j).natAbs ≤ V)
    (he : ∀ j, (y.stock j : ℤ) = x.stock j + (p : ℤ)*effect T j + volume C n j + effect W j)
    (hg : ∀ j, Floor G x j ∨ reserve V p T W C n ≤ min (x.stock j) (y.stock j))
    (k : ℕ) (hk : k ≤ p) :
    ∃ u z, Run G x u z ∧ z.pc = x.pc ∧
      u.length = k*T.length + total C (fun i => amount p (n i) k) ∧
      ∀ j, (z.stock j : ℤ) = atCut x T C n p k j := by
  induction k with
  | zero => exact ⟨[],x,.nil _,rfl,by simp [total],by simp [atCut,volume]⟩
  | succ k ih =>
    obtain ⟨u,z,hu,hz,hl,hx⟩ := ih (by omega)
    obtain ⟨v,hv,hv',hf⟩ := one_tour ht C hc n p k
    have hj (j) : Floor G z j ∨ v.length * V ≤ z.stock j :=
      (cut_credit hp hw hc hb he hg (k := k) (by omega) hu hx j).imp id
        (le_trans (tour_credit hp hv'))
    have hv₁ : Walk G z.pc v x.pc := by rw [hz];exact hv
    obtain ⟨r,hr,hr'⟩ := hv₁.pay_floor hb hj
    refine ⟨_,r,hu.append hr,hr',?_,fun j => ?_⟩
    · rw [List.length_append,hl,hv',Nat.succ_mul k,← total_step C n p k]
      omega
    · rw [hr.effect_eq,hx,hf,atCut,atCut,← volume_step C n p k,Int.natCast_succ,add_mul,one_mul]
      omega

theorem guarded_visit : GuardedVisit := by
  intro d I _ G x y T W C n p V hp ht hw hc hb he hg
  obtain ⟨u,z,hu,hz,hl,hx⟩ := completed hp ht hw hc hb he hg p le_rfl
  have hm : W.length*V ≤ credit V p T W C n := by
    unfold credit
    exact Nat.mul_le_mul_right _ (Nat.le_add_left ..)
  have hj (j) : Floor G z j ∨ W.length * V ≤ z.stock j :=
    (cut_credit hp hw hc hb he hg le_rfl hu hx j).imp id (le_trans hm)
  have hw' : Walk G z.pc W y.pc := by rw [hz];exact hw
  obtain ⟨r,hr,hr'⟩ := hw'.pay_floor hb hj
  have e : r = y := by
    apply Config.eq hr'
    intro j
    have h : (r.stock j : ℤ) = y.stock j := by
      rw [hr.effect_eq,hx,atCut,he]
      simp only [amount_last hp]
    exact_mod_cast h
  subst r
  refine ⟨_,hu.append hr,?_⟩
  rw [List.length_append,hl]
  simp only [amount_last hp]

end VASS.Ordinary.Rounding
