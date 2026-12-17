import Statements.FLOffsets
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! FL §2. Between two witnesses of low stock choose a cut with
maximum stock. Peaks three stretches apart enclose a complete
request interval, also when a peak lies in another request. -/

namespace VASS.Ordinary.Raw.Terminal.Redemption.FL

open Linear Linear.Ordered Linear.Ledger Linear.Selection

structure OrderedIntervals {n : ℕ} (first last : Fin n → ℕ) : Prop where
  nonempty : ∀ i, first i ≤ last i
  separated : ∀ i j, i < j → last i < first j

def PeakSeparation {d n : ℕ} (W : Stretches d) (first last : Fin n → ℕ) :=
  ∀ i j, i+3 ≤ j → j < W.count →
    ∃ l, W.peaks i < first l ∧ last l ≤ W.peaks j

theorem stretches_from_intervals {d n A : ℕ}
    (first last : Fin (n+1) → ℕ) (order : OrderedIntervals first last)
    (T R : Finset (Fin d)) (S : ℕ → Stock d) (offset : Fin d → ℝ) (s : ℝ)
    (hR : R ⊆ T) (hs : 0 < s)
    (hpaid : ∀ k j, j ∈ T → 0 ≤ S k j)
    (haffine : ∀ k j, j ∈ T \ R → |S k j - offset j| ≤ (A:ℝ)*mass R (S k))
    (low : ∀ i, ∃ k, first i ≤ k ∧ k ≤ last i ∧ mass R (S k) < s)
    (high : ∀ (i : Fin n), ∃ k,
      last ⟨i.val,by omega⟩ ≤ k ∧ k ≤ first ⟨i.val+1,by omega⟩ ∧ s ≤ mass R (S k)) :
    ∃ W : Stretches d, W.tests = T ∧ W.basis = R ∧ W.count = n ∧ W.stock = S ∧
      W.scale = s ∧ Geometry W A offset ∧
      (∀ i : Fin (n+1), first i ≤ W.cuts i ∧ W.cuts i ≤ last i) ∧
      PeakSeparation W first last := by
  classical
  choose c hc using low
  let cuts (i : ℕ) := if hi : i ≤ n then c ⟨i,by omega⟩ else 0
  have read_cut (i : Fin (n+1)) : cuts i = c i := by
    have hi := i.isLt
    simp [cuts,show i.val ≤ n by omega]
  have ordered {i j : ℕ} (hij : i < j) (hj : j ≤ n) : cuts i < cuts j := by
    let i₀ : Fin (n+1) := ⟨i,by omega⟩
    let j₀ : Fin (n+1) := ⟨j,by omega⟩
    have hh := order.separated i₀ j₀ hij
    exact (read_cut i₀).le.trans_lt ((hc i₀).2.1.trans_lt
      (hh.trans_le ((hc j₀).1.trans (read_cut j₀).ge)))
  have low_cut {i : ℕ} (hi : i ≤ n) : mass R (S (cuts i)) < s := by
    let ii : Fin (n+1) := ⟨i,by omega⟩
    rw [show cuts i = c ii from read_cut ii]
    exact (hc ii).2.2
  have witness (i : Fin n) : ∃ k, cuts i ≤ k ∧ k ≤ cuts (i.val+1) ∧ s ≤ mass R (S k) := by
    let i₀ : Fin (n+1) := ⟨i.val,by omega⟩
    let i₁ : Fin (n+1) := ⟨i.val+1,by omega⟩
    obtain ⟨k,hl,hr,hh⟩ := high i
    exact ⟨k,(read_cut i₀).le.trans ((hc i₀).2.1.trans hl),
      hr.trans ((hc i₁).1.trans (read_cut i₁).ge),hh⟩
  have maximal (i : Fin n) : ∃ t, cuts i < t ∧ t < cuts (i.val+1) ∧
      s ≤ mass R (S t) ∧ ∀ k, cuts i ≤ k → k ≤ cuts (i.val+1) →
        mass R (S k) ≤ mass R (S t) := by
    let I := Finset.Icc (cuts i) (cuts (i.val+1))
    obtain ⟨k,hk₁,hk₂,hs'⟩ := witness i
    have hmem : k ∈ I := Finset.mem_Icc.mpr ⟨hk₁,hk₂⟩
    obtain ⟨t,ht,hmax⟩ := I.exists_max_image (fun k => mass R (S k)) ⟨k,hmem⟩
    have he := Finset.mem_Icc.mp ht
    have hpeak := hs'.trans (hmax k hmem)
    refine ⟨t,?_,?_,hpeak,fun k hl hr => hmax k (Finset.mem_Icc.mpr ⟨hl,hr⟩)⟩
    · apply lt_of_le_of_ne he.1
      intro e
      rw [← e] at hpeak
      exact (not_lt_of_ge hpeak) (low_cut (by have := i.isLt; omega))
    · apply lt_of_le_of_ne he.2
      intro e
      rw [e] at hpeak
      exact (not_lt_of_ge hpeak) (low_cut (by have := i.isLt; omega))
  choose t ht using maximal
  let peaks (i : ℕ) := if hi : i < n then t ⟨i,hi⟩ else 0
  have peak_pos (i : ℕ) (hi : i < n) :
      cuts i < peaks i ∧ peaks i < cuts (i+1) ∧ s ≤ mass R (S (peaks i)) ∧
      ∀ k, cuts i ≤ k → k ≤ cuts (i+1) → mass R (S k) ≤ mass R (S (peaks i)) := by
    simpa only [peaks,dif_pos hi] using ht ⟨i,hi⟩
  let W : Stretches d := ⟨T,R,n,cuts,peaks,fun i => mass R (S (peaks i)),S,s⟩
  refine ⟨W,rfl,rfl,rfl,rfl,rfl,
    ⟨hR,hs,fun {_ _} hij hj => ordered hij hj,hpaid,haffine,?_,?_,?_,?_⟩,?_,?_⟩
  · exact fun i hi => (low_cut hi).le
  · intro i hi
    exact ⟨(peak_pos i hi).1,(peak_pos i hi).2.1,rfl⟩
  · exact fun i hi => (peak_pos i hi).2.2.1
  · exact fun i hi => (peak_pos i hi).2.2.2
  · intro i
    change first i ≤ cuts i ∧ cuts i ≤ last i
    rw [read_cut i]
    exact ⟨(hc i).1,(hc i).2.1⟩
  intro i j hij hj
  have hjₙ : j < n := hj
  have hi : i < n := by omega
  let l : Fin (n+1) := ⟨i+2,by omega⟩
  let i₁ : Fin (n+1) := ⟨i+1,by omega⟩
  let j₀ : Fin (n+1) := ⟨j,by omega⟩
  have hil : i₁ < l := by change i+1 < i+2; omega
  have hlj : l < j₀ := by change i+2 < j; omega
  exact ⟨l,(peak_pos i hi).2.1.trans ((read_cut i₁).le.trans_lt
    ((hc i₁).2.1.trans_lt (order.separated i₁ l hil))),
    (order.separated l j₀ hlj).le.trans
      ((hc j₀).1.trans ((read_cut j₀).ge.trans (peak_pos j hjₙ).1.le))⟩

theorem PeakSeparation.price_gap {d n : ℕ} {W : Stretches d}
    {first last : Fin n → ℕ} (sep : PeakSeparation W first last)
    {p : ℕ → ℝ} (mono : Monotone p) (jump : ∀ l, 4 ≤ p (last l+1)-p (first l))
    {i j : ℕ} (hij : i+3 ≤ j) (hj : j < W.count) :
    4 ≤ p (W.peaks j+1)-p (W.peaks i+1) := by
  obtain ⟨l,hl,hr⟩ := sep i j hij hj
  have h₁ := mono (show W.peaks i+1 ≤ first l by omega)
  have h₂ := mono (show last l+1 ≤ W.peaks j+1 by omega)
  linarith only [jump l,h₁,h₂]

end VASS.Ordinary.Raw.Terminal.Redemption.FL
