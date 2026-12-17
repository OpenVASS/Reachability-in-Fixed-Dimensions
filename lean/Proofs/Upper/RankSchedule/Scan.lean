import Statements.LocalScan
import Proofs.Upper.RankSchedule.Window
import Proofs.Upper.Accounting.Scales
import Proofs.Upper.Axes.Budget

/-! The entry size of the three counters is elementary. At every
subsequent visit, the outer bound follows from descent, even when
the list has grown. The two smaller counts may restart. -/

namespace VASS.Budget.ScanState

open Ordinary Bounds

theorem size_elementary : ∃ b, ∀ d B n p m s, d ≤ s → B ≤ s → n ≤ s → p ≤ s → m ≤ s →
    size d B n p m ≤ elementary b s := by
  have h := elementary_start (id : ℕ → ℕ)
  have hu := ((Within.const 2).mul h).add (.const 1)
  have ho := h.mul ((h.add (.const 2)).mul hu)
  have hw := (((Within.const 4).mul h).add (.const 8)).pow ((h.mul h).add (.const 4))
  obtain ⟨b,hb⟩ := (Within.const 1).add ((ho.add hw).add h)
  refine ⟨b,?_⟩
  intro d B n p m s hd hB hn hp hm
  have ht : 1+(s*((s+2)*(2*s+1))+Scan.width s (s*s+4)+s) ≤ elementary b s := hb s
  have ht' : opening d B n ≤ s*((s+2)*(2*s+1)) :=
    Nat.mul_le_mul hn (Nat.mul_le_mul (Nat.add_le_add_right hB _)
      (by unfold Pending.unitCost; omega))
  have hs := Scan.width_le hd hp
  unfold size
  omega

theorem Local.schedule {d B n m : ℕ} {P I : Type} [Fintype P] {T pay x goal c}
    (h : Local d B n m P I T pay x goal)
    (hc : size d B n (Fintype.card P) m ≤ c) : Schedule T pay c x goal := by
  obtain ⟨live,start,safe,step⟩ := h
  let within := fun u : ScanState d P I => Pending.total B u.active ≤ opening d B n
  let atKey := fun k a => ∃ u, k = counter B u ∧ within u ∧ live u a
  have bound (u : ScanState d P I) (a : ℕ) (hu : within u) (ha : live u a) :
      (counter B u).Fits c := by
    obtain ⟨⟨R,W,valid,hw⟩,hm⟩ := safe u a ha
    have hf := fits hu hw le_rfl hm
    unfold Counter.Fits at *
    omega
  refine ⟨atKey,?_,?_⟩
  · rcases start with h | ⟨u,hl,ha⟩
    · exact .inl h
    have hu : within u := (Pending.initial_le B u.active).trans (Nat.mul_le_mul_right _ hl)
    exact .inr ⟨_,bound u x hu ha,u,rfl,hu,ha⟩
  · rintro _ a _ ⟨u,rfl,hu,ha⟩
    obtain ⟨r,hr,Q,hQ,hv⟩ := step u a ha
    refine ⟨r,hr,Q,hQ,fun v h => ?_⟩
    obtain ⟨y,hy,hg⟩ := hv v h
    refine ⟨y,hy,?_⟩
    rcases hg with g | ⟨w,hw,hl⟩
    · exact .inl g
    have ht : within w := hw.total.trans hu
    exact .inr ⟨_,hw.earlier,bound w y ht hl,w,rfl,ht,hl⟩

theorem scan_accounting : ScanAccounting := ⟨size_elementary,Local.schedule⟩

end VASS.Budget.ScanState
