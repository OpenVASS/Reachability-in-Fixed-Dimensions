import Statements.FaceCut
import Proofs.Upper.RangeStock.Max

/-! Use the minimum tested mass among the old cuts as the reference
stock. The minimum still pays for all variation, and every cut lies
within twice that variation of the minimum. -/

namespace VASS.Ordinary.Raw.Terminal.Outer.Alphabet

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection Retain Redemption

variable {d n P a b c K E L M N k j l h U s : ℕ} {G : List (Arc d)} {C : Chunk d}
    {H V : Space d} {T R S : Finset (Fin d)} {x y z : Stock d}
    {p q r t f g : List (Stock d)} {D B : Visit d P}
    {cs ds es us vs : List (Visit d P)} {α β A : ℝ} {μ ν τ : ℕ → ℕ}

theorem cut_distance (x : Stock d) (T : Finset (Fin d)) (hu : q <+: p) :
    mass T x ≤ mass T (x+q.sum) + travel T p ∧
      mass T (x+q.sum) ≤ mass T x + travel T p := by
  obtain ⟨r,rfl⟩ := hu
  rw [travel_append]
  have hh : mass T x ≤ mass T ((x+q.sum)+expense q) := by
    apply mass_le
    intro i _
    simp only [Pi.add_apply]
    linarith only [(abs_le.mp (abs_sum q i)).1]
  have ht : mass T (x+q.sum) ≤ mass T (x+expense q) :=
    mass_le fun i _ => add_le_add le_rfl (abs_le.mp (abs_sum q i)).2
  rw [mass_add] at hh
  rw [mass_add T x (expense q)] at ht
  change mass T x ≤ mass T (x+q.sum) + travel T q at hh
  change mass T (x+q.sum) ≤ mass T x + travel T q at ht
  constructor <;> linarith only [hh,ht,travel_nonneg T r]

theorem choose_floor (ha : 0 ≤ A) (hf : Ledger.Floor T x p A)
    (hv : Ledger.travel T p ≤ M*A) :
    ∃ α : ℝ, 0 ≤ α ∧ Ledger.Floor T x p α ∧ Ledger.travel T p ≤ M*α ∧
      ∀ u, u <+: p → mass T (x+u.sum) ≤ ((2*M+1:ℕ):ℝ)*α := by
  classical
  have hne : p.inits.toFinset.Nonempty :=
    ⟨[],List.mem_toFinset.mpr ((List.mem_inits _ _).mpr List.nil_prefix)⟩
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image _ (fun v => mass T (x+v.sum)) hne
  have hup := (List.mem_inits _ _).mp (List.mem_toFinset.mp hu)
  have hc := hv.trans (mul_le_mul_of_nonneg_left (hf _ hup) (Nat.cast_nonneg _))
  refine ⟨_,ha.trans (hf _ hup),?_,hc,?_⟩
  · exact fun v h => hmin v (List.mem_toFinset.mpr ((List.mem_inits _ _).mpr h))
  intro v h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith only [(cut_distance x T hup).1,(cut_distance x T h).2,hc]

end VASS.Ordinary.Raw.Terminal.Outer.Alphabet
