import Proofs.Upper.Periods.Batch

/-! Uniform cost of an exact closed walk with sign-compatible periods.
The number of keys depends on the graph data, even when the original
walk traverses a cycle arbitrarily often. -/

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}

variable {r m n M k : ℕ} {c : List (Arc d)}
variable {j l : Fin d} {a : List (Arc d)}
variable {cs ds : List (List (Arc d))} {z₁ z₂ z₃ : Row d}
variable {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

open Bounds

theorem scheduleCost_bound (a b : ℕ) :
    ∃ c, ∀ L, scheduleCost (elementary b (elementary a L)) ≤ elementary c L := by
  have h := ((elementary_start (id : ℕ → ℕ)).elementary a).elementary b
  have h₂ := h.mul h
  have h₃ := h₂.mul h
  have hs := (((Within.const 2).mul h₃).add (.const 1)).pow h
  have ht := (h₃.add h₂).add (h.add (.const 1))
  exact ((h₂.add h).add h).add (hs.mul ht)

theorem Batch.mono (h : Batch G a L cs) (h' : L ≤ B) : Batch G a B cs :=
  ⟨h.1.trans h',h.2⟩

theorem planar_schedule : PlanarSchedule := by
  obtain ⟨r,hr⟩ := batch_split
  obtain ⟨b,hb⟩ := planar_multiple
  obtain ⟨c,hc⟩ := scheduleCost_bound r b
  refine ⟨c,?_⟩
  intro d G w p L hd hl hv hg hw
  let A := elementary r L
  let B := elementary b A
  have hA : L ≤ A := (Nat.le_add_right L r).trans (elementary_ge r L)
  have hB : A ≤ B := (Nat.le_add_right A b).trans (elementary_ge b A)
  have hAB := hA.trans hB
  obtain ⟨a,cs,bs,ha,hm,hs,ht,hq,he⟩ := hr G w p L hd hl hv hw
  have H (t) (g : t ∈ bs) : Batch G a B t ∧ Multiple G a p B t ∧
      Linear.Aligned (effect w) (effect t.flatten) := by
    obtain ⟨ht,hf⟩ := hq t g
    exact ⟨ht.mono hB,hb G a p t A (hl.trans hA)
      (fun _ h _ => (hv _ h _).trans hA) hg ha hm ht,hf⟩
  obtain ⟨u,k,hk,hu,hu'⟩ := aggregate ha (hl.trans hAB)
    (fun _ h _ => (hv _ h _).trans hAB) (hd.trans hAB) (hm.trans hB) (ht.mono hB) H he
  exact ⟨a,u,k,hk.trans (hc L),hs,hu,hu'⟩

end VASS.Ordinary.Raw.Plane
