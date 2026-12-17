import Proofs.Upper.TimedSites.Side

namespace VASS.Ordinary.Raw.Terminal

open Travel Linear Linear.Ordered Linear.Grouping Linear.Selection

variable {d n k L V h s U B E : ℕ} {G w u v : List (Arc d)} {x y z : Config d}
  {J D W : Finset (Fin d)} {H : Space d} {A : Chunk d} {a : Arc d}
  {t us vs : List (Site d)} {Y : Site d} {m : Fin n → Stock d}
  {cs : List (Chunk d)} {α : Stock d} {N : ℕ}

theorem side_stock_rule : SideStockRule := by
  intro d G J W x y w cs s h U L E B hs ht
  choose! f hf using ht
  let make (C : Chunk d) : MovementPlan d := ⟨C,f C⟩
  have he : (cs.map make).map MovementPlan.part = cs := by
    rw [List.map_map];exact List.map_id _
  refine ⟨_,MovementPlan.assemble hs he ?_⟩
  intro Z hZ
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hZ
  exact hf C hC

theorem Sweep.parts (h₀ : Sweep G s h U W x w y cs) :
    ∀ C ∈ cs, C.Good G s h U ∧ C.waiting ⊆ W := by
  induction h₀ with
  | nil => simp
  | cons ha _ ih =>
    intro C hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨ha,Finset.Subset.refl _⟩
    exact ⟨(ih C hc).1,(ih C hc).2.trans ha.progress.1⟩

theorem line_side : LineSide := by
  obtain ⟨b,hb⟩ := timed_sites
  refine ⟨b,?_⟩
  intro d G H J W x y w cs L s h U hd hl hv hg hs hc
  exact side_stock_rule _ _ _ _ _ _ _ _ _ _ _ _ _ hs
    (fun C hC => hb G H C _ L s h U hd hl hv hg (hs.parts C hC).1 (hc C hC))

end VASS.Ordinary.Raw.Terminal
