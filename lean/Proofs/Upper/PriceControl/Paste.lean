import Statements.PriceControl
import Proofs.Upper.HighRoot.Theorem

namespace VASS.Ordinary.Travel.Pricing

open Linear Finset Matrix Span
open scoped Classical

variable {s r u v : Span} {t a j n h : ℕ} {d L D E M p N : ℕ}
    {I J K O : Type} {X Y : Track d I J K O} {A : Data} {G H : Layout O}
    {U V P : Finset O} {i k : O} {b δ θ ρ : ℝ} {z z' : ℕ → O → ℝ}
    {S : Shorten.Setup} {F : ℕ → K → Frame I}
    {W : Finset O} {G₀ : Layout O} {m R T B q x y w c : ℝ} {Q : Finset Span}
    {C Z L₀ M₀ γ σ : ℝ} {Y₀ : Track d I J K O}
    {a₀ a₁ a₂ g f : ℝ} {u₀ v₀ : O → ℝ}
    {pick : ℕ → Span} {D₀ : Span → Layout O} {α β : ℝ}

namespace Span

theorem divides.selection (hd : s.divides Q) : ∃ pick, s.selects Q pick := by
  letI : Nonempty Span := ⟨s⟩
  choose! pick h using fun t ht => (hd.2 t ht).exists
  exact ⟨pick,h⟩

theorem divides.picked (hd : s.divides Q) (hs : s.selects Q pick) (hr : r ∈ Q) (ht : t ∈ r.times) :
    pick t = r := by
  have he := (hd.1 r hr).2.times ht
  exact (hd.2 t he).unique (hs t he) ⟨hr,ht⟩

theorem selects.link (hs : s.selects Q pick) (ht : t ∈ s.links) (he : pick t = pick (t+1)) :
    t ∈ (pick t).links := by
  have hl := (hs t (link_left ht)).2
  have hr := (hs _ (link_right ht)).2
  rw [← he] at hr
  exact mem_links.mpr ⟨(mem_times.mp hl).1,(mem_times.mp hr).2⟩

theorem divides.paste_fee (hd : s.divides Q) (hs : s.selects Q pick)
    (D₀ : Span → Layout O) (i : O) :
    s.fee ((Layout.paste pick D₀).cut i) ((Layout.paste pick D₀).peak i) =
      ∑ r ∈ Q, r.fee ((D₀ r).cut i) ((D₀ r).peak i) := by
  rw [fee_markers,← hd.total]
  apply sum_congr rfl
  intro r hr
  rw [fee_markers]
  apply sum_congr rfl
  intro t ht
  have he := hd.picked hs hr ht
  have h₁ := (hd.1 r hr).2.1
  have h₂ := mem_times.mp ht
  have hi : s.lo ≤ t := h₁.trans h₂.1
  simp only [Layout.paste,he]
  by_cases hl : t = r.lo
  · rw [if_pos (Or.inl hl : t = r.lo ∨ (D₀ r).cut i (t-1))]
    by_cases ht' : t = s.lo
    · rw [if_pos (Or.inl ht')]
    have hv : t-1 ∈ s.times := mem_times.mpr ⟨by omega,lt_of_le_of_lt
      (Nat.sub_le _ _) (mem_times.mp ((hd.1 r hr).2.times ht)).2⟩
    have hh : pick (t-1) ≠ r := by
      intro e
      have hw := (hs _ hv).2
      rw [e] at hw
      have := mem_times.mp hw
      omega
    rw [show t-1+1 = t by omega,he,if_pos (Or.inr (Or.inl hh))]
  have hu : t-1 ∈ r.times := mem_times.mpr (by omega)
  simp [show t-1+1 = t by omega,he,hd.picked hs hr hu,hl,show t ≠ s.lo by omega]

theorem divides.paste_sum (hd : s.divides Q) (hs : s.selects Q pick)
    (D₀ : Span → Layout O) (U : Finset O) :
    (Layout.paste pick D₀).sum s U = ∑ r ∈ Q, (D₀ r).sum r U := by
  unfold Layout.sum
  rw [sum_comm (s:=Q)]
  exact sum_congr rfl fun i _ => hd.paste_fee hs D₀ i

end Span

namespace Layout

theorem same_paste (he : label ((paste pick D₀).cut i) a =
    label ((paste pick D₀).cut i) t) : pick a = pick t := by
  have h (u v : ℕ) (hu : u ≤ v)
      (h' : label ((paste pick D₀).cut i) u = label ((paste pick D₀).cut i) v) :
      pick u = pick v := by
    induction v,hu using Nat.le_induction with
    | base => rfl
    | succ v hv ih =>
      have hc := of_label_eq h' hv (Nat.lt_succ_self v)
      exact (ih (h'.trans (label_edge.mpr hc).symm)).trans
        (not_not.mp fun ne => hc (Or.inl ne))
  exact (le_total a t).elim (fun ha => h _ _ ha he) (fun ht => (h _ _ ht he.symm).symm)

theorem paste_refines (hd : s.divides Q) (hs : s.selects Q pick) (hr : r ∈ Q)
    (D₀ : Span → Layout O) (U : Finset O) : (paste pick D₀).Refines (D₀ r) r U := by
  intro i _ t ht he
  exact Or.inr (by rw [hd.picked hs hr (link_left ht)]; exact he)

end Layout

end VASS.Ordinary.Travel.Pricing
