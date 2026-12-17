import Proofs.Upper.MultiStore.Prefixes

namespace VASS.Ordinary.MultiStore

variable {d B : ℕ} {G H w : List (Arc d)} {f : Row d} {fs : List (Row d)}
    {p q : ℕ} {a : Arc d} {x y : Config d}

theorem correct : Correct := by
  intro d G B fs x y w
  induction fs generalizing w with
  | nil =>
    have hi : project B ([] : List (Row d)) = id := by funext e;rfl
    simp [graph,lift,hi]
  | cons f fs ih =>
    constructor
    · rintro ⟨h,hb⟩
      obtain ⟨_,v,hv,rfl⟩ := (ih _).mp ⟨h,fun a ha => hb a (List.mem_cons_of_mem _ ha)⟩
      have hc := (checked_iff h).mp (hb f List.mem_cons_self)
      have ht := (checked_iff hv).mpr ((checked_map x v fs).mp hc)
      obtain ⟨u,hu,he⟩ := Store.forward hv ht
      exact ⟨fun a ha => (hb a ha).start,u,hu,by rw [map_cons,he]⟩
    · rintro ⟨hb,u,hu,rfl⟩
      have hf : (Linear.read f (lift B x fs).stock).natAbs ≤ B := by
        rw [stock_lift];exact hb f List.mem_cons_self
      have he := (Store.product_correct (graph G B fs) f B (lift B x fs)
        (lift B y fs) (u.map (Store.project B))).mpr ⟨hf,u,hu,rfl⟩
      rw [map_cons]
      obtain ⟨h,hg⟩ := (ih _).mpr
        ⟨fun a ha => hb a (List.mem_cons_of_mem _ ha),_,he.1,rfl⟩
      refine ⟨h,fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact (checked_iff h).mpr ((checked_map _ _ _).mpr ((checked_iff he.1).mp he.2))
      · exact hg a ha

end VASS.Ordinary.MultiStore
