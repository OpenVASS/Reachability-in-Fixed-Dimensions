import Statements.PriceIntervals

namespace VASS.Ordinary.Travel.Pricing

open Finset

variable {s r u v : Span} {t a b j n : ℕ} {z q : ℕ → Prop} {f g : ℕ → ℝ}
  {P Q : Finset Span}

namespace Span

open scoped Classical

@[simp] theorem mem_times : t ∈ s.times ↔ s.lo ≤ t ∧ t < s.hi := mem_Ico

@[simp] theorem mem_links : t ∈ s.links ↔ s.lo ≤ t ∧ t+1 < s.hi := by
  rw [links,mem_Ico]
  omega

theorem mem_good (ht : t ∈ s.times) : s.good :=
  lt_of_le_of_lt (mem_times.mp ht).1 (mem_times.mp ht).2

theorem good.lo_mem (h : s.good) : s.lo ∈ s.times := mem_times.mpr ⟨le_rfl,h⟩

theorem good.last_mem (h : s.good) : s.last ∈ s.times := by
  unfold good at h
  simp only [mem_times,last]
  omega

theorem le_last (ht : t ∈ s.times) : t ≤ s.last := Nat.le_sub_one_of_lt (mem_times.mp ht).2

theorem good.end_eq (h : s.good) : s.last+1 = s.hi := by
  unfold good at h
  unfold last
  omega

theorem link_left (ht : t ∈ s.links) : t ∈ s.times := by
  simp only [mem_times,mem_links] at *
  omega

theorem link_right (ht : t ∈ s.links) : t+1 ∈ s.times := by
  simp only [mem_times,mem_links] at *
  omega

theorem link_of_lt (ha : a ∈ s.times) (hb : b ∈ s.times) (he : a < b) : a ∈ s.links :=
  mem_links.mpr ⟨(mem_times.mp ha).1,lt_of_le_of_lt he (mem_times.mp hb).2⟩

theorem between (ha : a ∈ s.times) (hb : b ∈ s.times) (h : a ≤ t) (h' : t ≤ b) :
    t ∈ s.times := mem_times.mpr ⟨(mem_times.mp ha).1.trans h,h'.trans_lt (mem_times.mp hb).2⟩

@[refl] theorem inside.refl (s : Span) : s.inside s := ⟨le_rfl,le_rfl⟩

theorem inside.trans (hr : r.inside s) (hs : s.inside u) : r.inside u :=
  ⟨hs.1.trans hr.1,hr.2.trans hs.2⟩

theorem inside.times (hr : r.inside s) : r.times ⊆ s.times := by
  simp only [inside] at hr
  intro t
  simp only [mem_times]
  omega

theorem inside.links (hr : r.inside s) : r.links ⊆ s.links := by
  simp only [inside] at hr
  intro t
  simp only [mem_links]
  omega

theorem inside_of_ends (hl : r.lo ∈ s.times) (hh : r.last ∈ s.times) : r.inside s := by
  simp only [mem_times,last] at *
  exact ⟨hl.1,by omega⟩

theorem whole.sub (hz : s.whole z) (hr : r.inside s) : r.whole z :=
  fun _ ht => hz _ (hr.links ht)

theorem steady.sub (hf : s.steady z f) (hr : r.inside s) : r.steady z f :=
  fun _ ht => hf _ (hr.links ht)

theorem along {R : ℕ → ℕ → Prop} (ha : a ∈ s.times) (hb : b ∈ s.times) (hle : a ≤ b)
    (h₀ : ∀ t, R t t) (ht : ∀ i j k, R i j → R j k → R i k)
    (h : ∀ t ∈ s.links, a ≤ t → t < b → R t (t+1)) : R a b := by
  induction b,hle using Nat.le_induction with
  | base => apply h₀
  | succ b he ih =>
    have hm := between ha hb he (Nat.le_succ _)
    exact ht _ _ _ (ih hm (fun t h₁ h₂ h₃ => h _ h₁ h₂ (Nat.lt_succ_of_lt h₃)))
      (h _ (link_of_lt hm hb (by omega)) he (Nat.lt_succ_self _))

theorem steady.eq (hf : s.steady z f) (hz : s.whole z) (ha : a ∈ s.times) (hb : b ∈ s.times) :
    f a = f b := by
  have H (i) (hi : i ∈ s.times) : f s.lo = f i :=
    along (R:=fun a b => f a = f b) (mem_good hi).lo_mem hi (mem_times.mp hi).1
      (fun _ => rfl) (fun _ _ _ => Eq.trans) (fun t ht _ _ => hf t ht (hz t ht))
  exact (H _ ha).symm.trans (H _ hb)

end Span

end VASS.Ordinary.Travel.Pricing
