import Statements.SpareEases
import Proofs.Upper.OmitTests.Cut
import Proofs.Upper.ReleaseCuts.First

/-! A non-pivot piece keeps the coordinates with stock below a multiple
of total travel. Equal projected ranks would contradict the mass bound. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption

open Travel Linear Linear.Ordered Linear.Grouping Linear.Ledger Linear.Selection

variable {d : ℕ} {H : Space d} {D R T U : Finset (Fin d)} {i : Fin d}
    {x y z : Stock d} {p q r u v w : List (Stock d)}
variable {K : Space d} {W : Finset (Fin d)} {L n m k F : ℕ} {A : ℝ}


namespace RankEases

theorem sum_mem (h : ∀ z ∈ p, z ∈ K) : p.sum ∈ K := by
  induction p with
  | nil => exact K.zero_mem
  | cons a p ih =>
    rw [List.sum_cons]
    exact K.add_mem (h _ (List.mem_cons_self ..))
      (ih fun _ hz => h _ (List.mem_cons_of_mem _ hz))

theorem cut_mem (hx : x ∈ K) (hm : ∀ z ∈ p, z ∈ K) (hu : u <+: p) :
    x+u.sum ∈ K :=
  K.add_mem hx (sum_mem fun z hz => hm z (hu.subset hz))

theorem forget (h : RankEases K T x p n) : Eases T x p n := by
  induction h with
  | nil => exact .nil _
  | cons hn hd _ _ _ hf hp _ ih => exact .cons hn hd hf hp ih

theorem start (h : RankEases K T x p n) : x ∈ K := by
  cases h with
  | nil _ hx => exact hx
  | cons _ _ _ hx => exact hx

theorem mem (h : RankEases K T x p n) : ∀ z ∈ p, z ∈ K := by
  induction h with
  | nil => simp
  | cons _ _ _ _ hm _ _ _ ih =>
    intro z hz
    exact (List.mem_append.mp hz).elim (hm z) (ih z)

theorem cuts (h : RankEases K T x p n) (hu : u <+: p) : x+u.sum ∈ K :=
  cut_mem h.start h.mem hu

theorem append (hu : RankEases K T x p n) (hv : RankEases K T (x+p.sum) q k) :
    RankEases K T x (p++q) (n+k) := by
  induction hu with
  | nil => simpa using hv
  | cons hn hd hr hx hm hf hp _ ih =>
    rw [List.append_assoc,Nat.succ_add]
    rw [List.sum_append,← add_assoc] at hv
    exact .cons hn hd hr hx hm hf hp (ih hv)

end RankEases

namespace SpareEases

variable {t : ℕ}

theorem rankEases (h : SpareEases K T t x p n) : RankEases K T x p n := by
  induction h with
  | nil _ hx => exact .nil _ hx
  | cons hn hd hr hx hm hf _ hp _ ih => exact .cons hn hd hr hx hm hf hp ih

theorem append (hu : SpareEases K T t x p n) (hv : SpareEases K T t (x+p.sum) q k) :
    SpareEases K T t x (p++q) (n+k) := by
  induction hu with
  | nil => simpa using hv
  | cons hn hd hr hx hm hf hb hp _ ih =>
    rw [List.append_assoc,Nat.succ_add]
    rw [List.sum_append,← add_assoc] at hv
    exact .cons hn hd hr hx hm hf hb hp (ih hv)

def Controls (K : Space d) (T : Finset (Fin d)) (L t : ℕ) :=
  1 ≤ t ∧ ∀ R ⊆ T, R.Nonempty → rankOn K R = rankOn K T → ∀ x ∈ K,
    (∀ i ∈ T, 0 ≤ x i) → ∃ i ∈ R, mass T x * t ≤ (L : ℝ) * x i

theorem drop (hc : Controls K T L t) (hl : 0 < L) (ht : 0 < rankOn K T)
    (hx : x ∈ K) (hp : Paid T x p) (hv : L * travel T p ≤ mass T x) :
    ∃ R, R ⊂ T ∧ rankOn K R < rankOn K T ∧ FreeOrder (T \ R) x p ∧
      (∀ i ∈ T \ R, t * travel T p ≤ x i) ∧ (∀ i ∈ R, x i < t * travel T p) := by
  classical
  let R := T.filter (fun i => x i < t * travel T p)
  have hs : R ⊆ T := Finset.filter_subset _ _
  have hd : rankOn K R < rankOn K T := by
    apply lt_of_le_of_ne (rankOn_mono K hs)
    intro he
    have hn : R.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h,rank_empty] at he
      exact ht.ne he
    obtain ⟨j,hj,hb⟩ := hc.2 R hs hn he x hx (fun _ hi => hp.start hi)
    have he' : x j < t * travel T p := (Finset.mem_filter.mp hj).2
    apply (mul_lt_mul_of_pos_left he' (Nat.cast_pos.mpr hl)).not_ge
    apply le_trans _ hb
    rw [mul_comm (t : ℝ),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
  have ho (i) (hi : i ∈ T \ R) : t * travel T p ≤ x i := by
    obtain ⟨hi,h⟩ := Finset.mem_sdiff.mp hi
    exact le_of_not_gt fun hlt => h (Finset.mem_filter.mpr ⟨hi,hlt⟩)
  refine ⟨R,⟨hs,fun h => hd.not_ge (rankOn_mono K h)⟩,hd,FreeOrder.of_expense ?_,
    ho,fun _ hi => (Finset.mem_filter.mp hi).2⟩
  intro i hi
  exact (le_travel (Finset.mem_sdiff.mp hi).1 p).trans
    ((le_mul_of_one_le_left (travel_nonneg T p) (by exact_mod_cast hc.1)).trans (ho i hi))

end SpareEases
end VASS.Ordinary.Raw.Terminal.Redemption
