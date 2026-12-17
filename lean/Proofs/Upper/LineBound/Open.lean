import Proofs.Upper.LineBound.Tour
import Proofs.Upper.LineBound.Limited
import Proofs.Upper.Periods.Theorem

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

def groups (d L : ℕ) := chunkSize d (trackSize L * L + 1)

theorem path_split (hl : G.length ≤ L) (hv : BoundUpdates G L)
    (hw : Walk G p w q) (hA : trackSize L + L ≤ D) (hB : groups d L ≤ D) :
    ∃ a cs, ∃ (bs : List (List (List (Arc d)))), Walk G p a q ∧ a.length+G.length ≤ D ∧
      Batch G a D cs ∧ (∀ t ∈ bs, Batch G a D t ∧ Linear.Aligned (effect w) (effect t.flatten)) ∧
      ∀ i, effect w i = effect a i + effect cs.flatten i +
        (bs.map fun t => effect t.flatten i).sum := by
  obtain ⟨a,cs,ha,h₁,h₂,h₃,h₄⟩ := Line.track_all hw hl G
  have hs : w ⊆ a := fun e h => h₂ e (hw.subset h) h
  have hm : a.length ≤ trackSize L := (Nat.le_of_succ_le h₁).trans
    ((Nat.mul_le_mul_right _ (Nat.succ_le_succ hl)).trans
      (Nat.le_add_right ..))
  have he : sumRows effect (a :: cs) = effect w := by
    funext i
    rw [effect_sums,List.flatten_cons,effect_append,effect_flatten]
    exact (h₄ i).symm
  have hc : ∀ v ∈ a :: cs, ∀ i, (effect v i).natAbs ≤ trackSize L * L := by
    intro v hv' i
    rcases List.mem_cons.mp hv' with rfl|h
    · exact (effect_bound ha.subset i L (fun _ h => hv _ h _)).trans (Nat.mul_le_mul_right _ hm)
    · exact ((h₃ v h).1.size hl hv _).trans
        (Nat.mul_le_mul_right _ (show L ≤ trackSize L from Nat.le_add_left ..))
  obtain ⟨t,bs,hp,ht,hg⟩ := partition_base hc
  have hn : chunkSize d (trackSize L * L + 1) ≤ D := hB
  have ht' (c) (h : c ∈ t ++ bs.flatten) : SimpleCycle G c ∧ c ⊆ a :=
    ⟨(h₃ _ (hp.symm.subset h)).1,(h₃ _ (hp.symm.subset h)).2.trans hs⟩
  refine ⟨a,t,bs,ha,(Nat.add_le_add hm hl).trans hA,⟨ht.trans hn,fun _ h =>
    ht' _ (List.mem_append_left _ h)⟩,?_,?_⟩
  · intro v h
    obtain ⟨hl,hh⟩ := hg _ h
    rw [he,effect_sums] at hh
    exact ⟨⟨hl.trans hn,fun c hc =>
      ht' c (List.mem_append_right _ (List.mem_flatten.mpr ⟨v,h,hc⟩))⟩,hh⟩
  · intro i
    rw [← he,effect_sums,List.flatten_cons,effect_append,regroup hp,add_assoc]

def spanCost (d B N : ℕ) := B*B+B+B+supportBound d N * batchCost B

theorem path_schedule (hl : G.length ≤ L) (hv : BoundUpdates G L) (hg : cycleRank G ≤ 2)
    (hw : Walk G p w q) (hr : ReachControl G q p)
    (hA : trackSize L + L ≤ D) (hB : groups d L ≤ D)
    (hD : D ≤ B) (hm : major D ≤ B) (hN : B*B*B ≤ 2^N) :
    ∃ a u k t, k ≤ spanCost d B N ∧ t ≤ supportBound d N ∧
      Counted G (effect w) p a q u k t ∧ effect u = effect w := by
  have hL : L ≤ D := (Nat.le_add_left ..).trans hA
  obtain ⟨a,cs,bs,ha,ht,hc,hq,he⟩ := path_split hl hv hw hA hB
  have H (t) (g : t ∈ bs) : Batch G a B t ∧ Multiple G a q B t ∧
      Linear.Aligned (effect w) (effect t.flatten) := by
    obtain ⟨h,hf⟩ := hq t g
    exact ⟨h.mono hD,path_multiple (hl.trans hL)
      (fun _ e _ => (hv _ e _).trans hL) hg ha hr ht h hm,hf⟩
  exact ⟨a,sparse_aggregate ha (hl.trans (hL.trans hD)) (fun _ e _ => (hv _ e _).trans
    (hL.trans hD)) hN (by omega) (hc.mono hD) H he⟩

end VASS.Ordinary.Raw.Plane
