import Proofs.Upper.Return.Guard

namespace VASS.Ordinary.Travel

variable {d p q V L A M B : ℕ} {G H w u v : List (Arc d)} {S F U : Finset (Fin d)}
    {x : Row d} {D : Lift d} {z y : Config d}

theorem freeze (hw : Walk G p w p) (hl : G.length ≤ L) (hv : BoundUpdates G V)
    (hs : U ⊆ S) (h : Legal S x w) (hz : Restores S w) (hb : Below (S \ U) x w B) :
    ∃ D : Lift d, Tracks D G p w S x ∧ D.live = U ∧
      D.graph.length ≤ storedSize d L B ∧ BoundUpdates D.graph V := by
  let F := S \ U
  let fs := units F
  obtain ⟨z,y,hz₁,hz₂,hr,ha,_⟩ := paid hw hv h 0
  have hf : F ⊆ S := Finset.sdiff_subset
  have hm := boxes (G := G) (fun i hi => ha i (hf hi)) hb
  obtain ⟨hi,u,hu,he⟩ := (MultiStore.correct _ _ _ _ _ _).mp ⟨hr,hm⟩
  let H := u.dedup
  let q := (MultiStore.lift B z fs).pc
  have he' : (MultiStore.lift B y fs).pc = q :=
    (lift_pc (hz₁.trans hz₂.symm) (ends_agree hr fun i h => hz i (hf h))).symm
  have hc : Walk (MultiStore.graph G B fs) q u q := by
    have ht := hu.walk
    rw [he'] at ht
    exact ht
  have h₁ : H ⊆ u := fun _ h => List.mem_dedup.mp h
  have h₂ : u ⊆ H := fun _ h => List.mem_dedup.mpr h
  have hg := h₁.trans hc.subset
  have ht := restrict_walk hc h₂
  have hlegal : Legal F x u := by
    apply (relabel_legal (f := MultiStore.control B fs)).mp
    rw [show u.map (relabel (MultiStore.control B fs)) = w from he]
    exact fun _ _ e i h' => h _ _ e i (hf h')
  have hreset : ∀ v, Walk H q v q → Restores F v := fun _ hv => restores_units hg hv
  refine ⟨⟨H,q,MultiStore.control B fs,u,U⟩,⟨hs,fun _ h' => MultiStore.edge (hg h'),
    (control_lift hi).trans hz₁,he,ht,h₁,rooted ht h₁,fun v hv =>
      ⟨preserve ht h₁ hlegal hreset hv,hreset _ hv⟩⟩,rfl,?_,?_⟩
  · exact (clamp_length (List.nodup_dedup _) hg).trans
      ((MultiStore.length_bound ..).trans
        (Nat.mul_le_mul hl (Nat.pow_le_pow_right (Store.positive B) (units_length F))))
  · exact fun _ he' i => hv _ (MultiStore.edge (hg he')) i

end VASS.Ordinary.Travel
