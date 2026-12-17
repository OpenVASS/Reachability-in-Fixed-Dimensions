import Proofs.Upper.Chain.Shift
import Proofs.Upper.Depth.Pay

namespace VASS.Ordinary.Central

variable {d : ℕ} {I : Type} {C : I → List (Arc d)} {S U : Finset I} {n m : I → ℕ}
    {G H v T W w : List (Arc d)} {x y z z' : Config d} {p V K E : ℕ}

theorem change_bridge (hb : ∀ a ∈ G, ∀ j, (a.change j).natAbs ≤ V)
    (hu : Update C n m K E)
    (h : Balance x C n S v z) (g : Balance x C m S v z') (hz : z'.pc = z.pc)
    (hr : Run G z w y) (he : ∀ j, inactive C j ∨ E+w.length*V ≤ z.stock j) :
    ∃ y', Run G z' w y' ∧ y'.pc = y.pc ∧ Balance x C m S (v ++ w) y' := by
  let Q := (G.map Arc.src).toFinset
  have hq : Depth.DataBound G Q V := fun a ha =>
    ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),hb a ha⟩
  have hh (j) : z.stock j ≤ z'.stock j ∨ 0+V*w.length ≤ z'.stock j := by
    rcases he j with hi | hi
    · exact .inl (unchanged h g hi).ge
    · rw [zero_add,mul_comm]
      exact .inr (hu.stored h g hi)
  obtain ⟨y',hy,hp,_⟩ := Depth.credit hr hq hz hh
  exact ⟨y',hy,hp,g.bridge hy⟩

theorem change_visit [DecidableEq I] (hb : ∀ a ∈ G, ∀ j, (a.change j).natAbs ≤ V)
    (hu : Update C n m K E)
    (h : Balance x C n S v z) (g : Balance x C m S v z') (hz : z'.pc = z.pc)
    (hd : Disjoint S U) (hs : H ⊆ G) (hp : 0 < p) (ht : Tour H z.pc T)
    (hw : Walk H z.pc W y.pc) (hc : ∀ i ∈ U, SimpleCycle H (C i))
    (hy : Balance x C n (S ∪ U) (v ++ travel p T W) y)
    (he : ∀ j, (inactive C j ∧ Floor H z j) ∨
      E + need V p K T W C n U ≤ min (z.stock j) (y.stock j)) :
    ∃ u y', Run G z' u y' ∧ y'.pc = y.pc ∧ Balance x C m (S ∪ U) (v ++ travel p T W) y' ∧
      u.length = (travel p T W).length + edges C m U := by
  have hy₀ (j) : inactive C j ∨ E ≤ y.stock j := by
    rcases he j with hi | hi
    · exact .inl hi.1
    · right;omega
  obtain ⟨y',hy',hg⟩ := hu.marking hy hy₀
  have ht' : Tour H z'.pc T := hz.symm ▸ ht
  have hw' : Walk H z'.pc W y'.pc := by rw [hz,hy'];exact hw
  have hstock (j) := (g.visit hd).mp hg j
  have hvol (j) :
      (y'.stock j : ℤ) = z'.stock j + (p : ℤ)*effect T j +
        Rounding.volume (fun i : U => C i.val) (fun i => m i.val) j + effect W j := by
    rw [volume_eq,hstock,travel_effect]
    omega
  have hm (j) : Floor H z' j ∨
      Rounding.reserve V p T W (fun i : U => C i.val) (fun i => m i.val) ≤
        min (z'.stock j) (y'.stock j) := by
    rcases he j with ⟨hi,hf⟩ | hi
    · exact .inl (floor_shift h g hz hi hf)
    · exact .inr ((hu.reserve U V p T W).trans (le_min
        (hu.stored h g (hi.trans (min_le_left ..)))
        (hu.stored hy hg (hi.trans (min_le_right ..)))))
  obtain ⟨u,hr,hl⟩ := Rounding.guarded_visit H z' y' T W (fun i : U => C i.val)
    (fun i => m i.val) p V hp ht' hw' (fun i => hc _ i.property)
    (fun a ha => hb a (hs ha)) hvol hm
  refine ⟨u,y',hr.mono hs,hy',hg,?_⟩
  rw [hl,total_eq,travel_length]
  omega

end VASS.Ordinary.Central
