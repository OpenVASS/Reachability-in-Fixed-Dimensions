import Proofs.Upper.Depth.Access
import Proofs.Upper.Depth.Reverse
import Proofs.Upper.Box.Capacity

/-! The same peaks pay for access from the two ends. This alternative
does not use strong connectivity, prices, or the even-dimensional bound. -/

namespace VASS.Ordinary.Depth

variable {d : ℕ}

def controls (G : List (Arc d)) := ((G.map Arc.src) ++ (G.map Arc.dst)).toFinset

theorem control_count (G : List (Arc d)) : (controls G).card ≤ 2*G.length :=
  (List.toFinset_card_le _).trans (by simp [two_mul])

theorem data (A : Instance d) : DataBound A.graph (controls A.graph) (2^A.size) := by
  intro a ha
  exact ⟨List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl
    (List.mem_map_of_mem (f := Arc.src) ha))),fun i => (A.change_lt ha i).le⟩

theorem data_back (A : Instance d) :
    DataBound (back A.graph) (controls A.graph) (2^A.size) := by
  intro a ha
  obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha
  have he := List.mem_reverse.mp ham
  exact ⟨List.mem_toFinset.mpr (List.mem_append.mpr (Or.inr
    (List.mem_map_of_mem (f := Arc.dst) he))),fun i => by
      simpa [Arc.reverse] using (A.change_lt he i).le⟩

theorem not_separate {A : Instance d} {w : List (Arc d)} {T : ℕ}
    (h : Run A.graph A.source w A.target)
    (hn : ¬ Separate A.graph A.source w Finset.univ T) :
    ∃ i, Eliminate.BoundedRun A i T w.length := by
  unfold Separate at hn
  push Not at hn
  obtain ⟨i,_,hi⟩ := hn
  refine ⟨i,w,h,le_rfl,fun u v y he hu => ?_⟩
  exact (lt_of_not_ge fun e => hi ⟨u,v,y,he,hu,e⟩).le

theorem both {A : Instance d} {w : List (Arc d)} {H : ℕ} (h : Run A.graph A.source w A.target)
    (hp : Separate A.graph A.source w Finset.univ
      (peak (controls A.graph).card (2^A.size) H d)) :
    Both A H (length (controls A.graph).card (2^A.size) H d) := by
  refine ⟨original (data A) h hp,?_⟩
  obtain ⟨v,z,hv,he,hl,hz⟩ := original (data_back A) h.reverse (hp.reverse h)
  have hw := hv.reverse
  rw [back_back] at hw
  exact ⟨back v,z,hw,he,by simpa using hl,hz⟩

def allowance (s : ℕ) := (2*s+2^s+s+3)^((s+3)^(s+1)+1)

theorem budget (A : Instance d) (H : ℕ) :
    let q := (controls A.graph).card
    max (length q (2^A.size) H d) (peak q (2^A.size) H d) ≤ allowance (A.size+H) := by
  intro q
  have hs : A.size ≤ A.size+H := Nat.le_add_right _ _
  have hd := A.width_le.trans hs
  have hq : q ≤ 2*(A.size+H) :=
    (control_count _).trans (Nat.mul_le_mul_left _ (A.count_le.trans hs))
  apply le_trans (polynomial ..)
  have he : 2^A.size ≤ 2^(A.size+H) := Nat.pow_le_pow_right (by decide) hs
  apply le_trans (Nat.pow_le_pow_left (show q+2^A.size+H+3 ≤
    2*(A.size+H)+2^(A.size+H)+(A.size+H)+3 by omega) _)
  apply Nat.pow_le_pow_right (Nat.succ_pos _)
  exact Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.add_le_add_right hd 3) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hd)))

open Bounds

theorem allowance_elementary : Within Price.family allowance := by
  have hs := Price.basic
  exact (((((Within.const 2).mul hs).add ((Within.const 2).pow hs)).add hs).add
    (.const 3)).pow (((hs.add (.const 3)).pow (hs.add (.const 1))).add (.const 1))

theorem split : Split := by
  obtain ⟨c,hc⟩ := allowance_elementary
  refine ⟨c,?_⟩
  rintro d A H ⟨w,hw⟩ L
  let q := (controls A.graph).card
  have hb : max (length q (2^A.size) H d) (peak q (2^A.size) H d) ≤ L :=
    (budget A H).trans (hc _)
  by_cases hp : Separate A.graph A.source w Finset.univ (peak q (2^A.size) H d)
  · obtain ⟨⟨u,x,hu,hx,hl,hd⟩,v,y,hv,hy,hl',hd'⟩ := both hw hp
    have he := (le_max_left _ _).trans hb
    exact Or.inr ⟨⟨u,x,hu,hx,hl.trans he,hd⟩,v,y,hv,hy,hl'.trans he,hd'⟩
  · obtain ⟨i,u,hu,hl,he⟩ := not_separate (A := A) hw hp
    exact Or.inl ⟨i,w.length,u,hu,hl,fun r s y er hr =>
      (he r s y er hr).trans ((le_max_right _ _).trans hb)⟩

end VASS.Ordinary.Depth
