import Statements.CommonMixture
import Proofs.Upper.LowWindows.Theorem

/-! Mix two plans at the same cuts. Scaling accounts for the
physical variation of the return as well as the new word. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR

open Travel Chain Linear Linear.Ordered Linear.Grouping Linear.Ledger Retain
open Outer hiding price
open Outer.RankSelection Outer.Alphabet Greedy Bounds
open Greedy.Marks hiding price

variable {d P n a b c e h i j k l r L M X N : ℕ} {G : List (Arc d)}
    {A : Chunk d} {V H : Space d} {Z : Reservation d} {T R S : Finset (Fin d)}
    {x y z : Stock d} {p q m : List (Stock d)} {F E : Visit d P}
    {cs ds fs : List (Visit d P)} {α β γ δ ε ρ σ : ℝ}
    {D U K B : ℕ} {I : Letter d P} {J : Letter d B}
    {O : Finset (Fin d)} {p₀ p₁ q₀ q₁ : List (Stock d)}
variable {u v : ℕ → ℝ} {E₀ : Finset ℕ} {s : ℝ} {f : ℕ → ℕ}
    {good bad : Finset (Window d)} {w : Window d}

theorem scale_budget (hb : Budget I p q) (ha : 0 ≤ α) :
    Budget I (scaled α p) (scaled α q) := by
  have he : (scaled α p).sum - (scaled α q).sum = α • (p.sum-q.sum) := by
    rw [sum_scaled,sum_scaled,smul_sub]
  refine ⟨he.symm ▸ hb.1.scale ha,?_⟩
  rw [he]
  have h := scaled_preserves hb.2 ha
  rw [append_scaled] at h
  exact h

theorem offer_mix (hp : OfferedAt G A a x) (hq : OfferedAt G A a y)
    (ha : 0 ≤ α) (hb : 0 ≤ β) : OfferedAt G A a (α • x + β • y) := by
  obtain ⟨z,hz,hx⟩ := hp
  obtain ⟨v,hv,hy⟩ := hq
  obtain rfl := hz.unique hv
  exact ⟨z,hz,(hx.scale ha).add (hy.scale hb)⟩

theorem combine_cuts (hp : AtCuts G A a b p) (hq : AtCuts G A a b q)
    (ha : 0 ≤ α) (hb : 0 ≤ β) :
    ∃ m, AtCuts G A a b m ∧ Together (scaled α p) (scaled β q) m := by
  induction hp generalizing q with
  | nil a =>
    have hn := hq.length
    have e : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst q
    exact ⟨[],.nil _,.nil⟩
  | cons hx hp ih =>
    cases hq with
    | nil =>
      have h := hp.le
      omega
    | cons hy hq =>
      obtain ⟨m,hm,ht⟩ := ih hq
      exact ⟨_,.cons (offer_mix hx hy ha hb) hm,.cons ht⟩

theorem convex_total (h : Together (scaled α p) (scaled β q) m) :
    m.sum = α • p.sum + β • q.sum := by rw [h.total,sum_scaled,sum_scaled]

theorem convex_moves (hp : Improves G A I T T x a b p p₀)
    (hq : Improves G A I T T x a b p q₀)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (he : α+β = 1) :
    ∃ m, Improves G A I T T x a b p m ∧ Together (scaled α p₀) (scaled β q₀) m := by
  obtain ⟨m,hm,ht⟩ := combine_cuts hp.1 hq.1 ha hb
  refine ⟨m,⟨hm,?_,?_,?_⟩,ht⟩
  · have h := ht.paid (hp.2.1.scale ha) (hq.2.1.scale hb)
    rwa [← add_smul,he,one_smul] at h
  · have h := combine_budgets (scale_budget hp.2.2.1 ha) (scale_budget hq.2.2.1 hb)
    have hw := select_budget (change_budget (split_allowance ha hb p) h) ht.preserves
    simpa [he,scaled] using hw
  intro i hi
  rw [convex_total ht,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    hp.2.2.2 i hi,hq.2.2.2 i hi,← add_mul,he,one_mul]

theorem convex_level (h : Together (scaled α p) (scaled β q) m)
    (he : α+β = 1) (R : Finset (Fin d)) (x : Stock d) (i : ℕ) :
    levelAt R x m i = α*levelAt R x p i + β*levelAt R x q i := by
  have ht := h.take i
  rw [take_scaled,take_scaled] at ht
  have eq : x+(m.take i).sum = α • (x+(p.take i).sum) + β • (x+(q.take i).sum) := by
    rw [convex_total ht,smul_add,smul_add,add_add_add_comm (α • x),← add_smul,he,one_smul]
  rw [levelAt,eq,mass_add,mass_scale,mass_scale]
  rfl

theorem level_nonneg (hp : Ledger.Paid T x p) (hr : R ⊆ T) (i : ℕ) :
    0 ≤ levelAt R x p i :=
  mass_nonneg (fun k hk => hp _ (List.take_prefix ..) k (hr hk))

end VASS.Ordinary.Raw.Terminal.Redemption.Plain.HR
