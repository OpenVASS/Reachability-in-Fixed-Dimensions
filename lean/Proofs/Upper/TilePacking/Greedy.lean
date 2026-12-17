import Proofs.Upper.TilePacking.Catalogue

/-! At a small cut, take any later initial cut with the same
projection. If none exists, charge the skipped edge to that projection
and remove it permanently from the catalogue. -/

namespace VASS.Ordinary.Travel.Pricing.Tiles

open Finset
open scoped Classical

variable {d k h t b p q r L M R B H m n : ℕ} {S T : Finset (Fin d)}
    {G u v w y z : List (Arc d)} {a : Arc d} {x x' : Row d} {i : Fin d}
    {s s' s₁ s₂ : Multiset (Pattern d)} {e : Pattern d}
    {A : Action d} {as : List (Action d)}
    {good ok : Row d → Prop} {X : Finset (Config d)}

def Cover (G : List (Arc d)) (S : Finset (Fin d)) (p : ℕ) (x : Row d)
    (w : List (Arc d)) (q m b n : ℕ) :=
  ∃ s, Packed G S p x w q s ∧ (∀ e ∈ s, e.Valid G S m b) ∧
    w.length ≤ covered s + missed (small S m) x w + n

theorem Cover.increase (hc : Cover G S p x w q m b n) (hn : n ≤ r) :
    Cover G S p x w q m b r := by
  obtain ⟨s,hs,hv,he⟩ := hc
  exact ⟨s,hs,hv,by omega⟩

theorem Cover.join (hu : Cover G S p x u q m b n)
    (hv : Cover G S q (x + effect u) v r m b t) : Cover G S p x (u ++ v) r m b (n+t) := by
  obtain ⟨s,h₁,h₂,h₃⟩ := hu
  obtain ⟨s',h₄,h₅,h₆⟩ := hv
  refine ⟨s+s',h₁.join h₄,?_,?_⟩
  · intro e he
    exact (Multiset.mem_add.mp he).elim (h₂ e) (h₅ e)
  rw [List.length_append,missed_append,covered_add]
  omega

theorem Cover.keep (h : Return G S S x p w) (hn : w ≠ []) (hs : small S m x)
    (hl : w.length ≤ b) : Cover G S p x w p m b 0 := by
  refine ⟨_,.keep h hn,?_,?_⟩
  · intro e he
    rw [Multiset.mem_singleton.mp he]
    exact marked_valid h hn hs hl
  simp

theorem Cover.skip (hw : Walk G p w q) (hl : Legal S x w)
    (he : w.length ≤ missed (small S m) x w + n) : Cover G S p x w q m b n :=
  ⟨0,.skip hw hl,by simp,by simpa⟩

theorem Cover.drop (hw : Walk G a.src (a::v) q) (hl : Legal S x (a::v))
    (hc : Cover G S a.dst (x + a.change) v q m b n)
    (hh : (if small S m x then 1 else 0) + n ≤ r) :
    Cover G S a.src x (a::v) q m b r := by
  change Legal S x ([a] ++ v) at hl
  have h₁ : Cover G S a.src x [a] a.dst m b (if small S m x then 1 else 0) := by
    refine Cover.skip (Walk.single (Walk.cons_iff.mp hw).2.1) (left_legal hl) ?_
    rw [missed,missed,List.length_singleton]
    split <;> omega
  have hh' : Cover G S a.dst (x + effect [a]) v q m b n := by
    simpa [step_effect,zero_effect] using hc
  exact (h₁.join hh').increase hh

theorem block_aux (hw : Walk G p w q) (hl : Legal S x w) (hx : Listed X S m x w)
    (hb : w.length ≤ b) (hn : w.length ≤ n) : Cover G S p x w q m b X.card := by
  induction n generalizing w p x X with
  | zero =>
    exact Cover.skip hw hl (by omega)
  | succ n ih =>
    by_cases he : small S m x ∧ Again S x w p
    · obtain ⟨hs,u,a,v,rfl,hu,hp⟩ := he
      obtain ⟨r,h₁,h₂⟩ := hw.cut
      obtain ⟨rfl,_,_⟩ := Walk.cons_iff.mp h₂
      have h₃ : a.src = p := congrArg Config.pc hp
      subst p
      have hr := marked_return h₁ hl hp
      rw [List.length_append] at hn hb
      have h₄ := List.length_pos_of_ne_nil hu
      have h₅ := ih h₂ (right_legal hl) hx.suffix (by omega) (by omega)
      exact ((Cover.keep hr hu hs (by omega : u.length ≤ b)).join h₅).increase (by omega)
    cases w with
    | nil => exact Cover.skip hw hl (by simp)
    | cons a v =>
      obtain ⟨rfl,_,hv⟩ := Walk.cons_iff.mp hw
      rw [List.length_cons] at hn hb
      have h₁ : Legal S (x + a.change) v := by
        change Legal S x ([a] ++ v) at hl
        simpa [step_effect,zero_effect] using right_legal hl
      by_cases hs : small S m x
      · have h₂ := hx.drop (fun h => he ⟨hs,h⟩)
        refine (ih hv h₁ h₂ (by omega) (by omega)).drop hw hl ?_
        have h₃ := hx.first hs
        rw [if_pos hs,card_erase_of_mem h₃]
        have := card_pos.mpr (show X.Nonempty from ⟨_,h₃⟩)
        omega
      refine (ih hv h₁ hx.tail (by omega) (by omega)).drop hw hl ?_
      simp [hs]

end VASS.Ordinary.Travel.Pricing.Tiles
