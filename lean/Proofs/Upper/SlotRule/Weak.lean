import Statements.SlotRule
import Proofs.Upper.VisitRule.Theorem
import Proofs.Upper.Components.Embed
import Proofs.Upper.SplitVisit.Support

namespace VASS.Ordinary.Raw

open Rounding Journey
variable {d p q b t L T B Q : ℕ} {G H W R w u v : List (Arc d)}
    {x y z : Config d} {S : Finset (Fin d)} {i : Fin d}
    {J K : Journey d} {f : Row d} {P : Sheet d}


open Store

variable {M N : ℕ}

theorem weak_route (hw : Run J.graph J.start J.word J.finish)
    (hv : BoundUpdates J.graph L) (hc : LowCost J.graph J.word f Q)
    (hm : J.graph.length * Store.width Q ≤ M) :
    ∃ K, PricedRoute J K f L M Q := by
  obtain ⟨hf,⟨c,hh,hg⟩,he⟩ := hc
  have hx : (0 : ℤ).natAbs ≤ Q := Nat.zero_le _
  have hy := he J.word [] (List.append_nil _).symm
  have hu := relabel (B := Q) (f := f) hw 0 (by simpa using he)
  rw [zero_add] at hu
  obtain ⟨u,hu,hu'⟩ := hu
  let H := u.dedup
  let K : Journey d := ⟨H,u,packAt Q J.start 0,packAt Q J.finish (cost f J.word)⟩
  have hs : H ⊆ u := fun _ e => List.mem_dedup.mp e
  have ht := hs.trans hu.subset
  have hK := hu.restrict (H := H) (fun _ e => List.mem_dedup.mpr e)
  have hl := (clamp_length (List.nodup_dedup u) ht).trans ((length_bound ..).trans hm)
  have hr := (cycleRank_mono ht).trans_lt (cycleRank_store Q ⟨c,hh,hg.ne'⟩)
  obtain ⟨js,bs,h⟩ := component_split _ _ _ _ hK
  refine ⟨K,⟨hK,rfl,rfl,hl,fun _ g i => hv _ (edge_facts (ht g)).1 i,hr,?_⟩,
    hf,⟨c,hh,hg⟩,ht,hs,hu',js,bs,h,fun A ha =>
      ⟨(h.slots A ha).embed_sub ht hf,h.local_words hs A ha⟩⟩
  rintro a b k ⟨v,hr,hn⟩
  have hu : Run J.graph (forget Q (atStock (packAt Q J.start 0) a))
      (v.map (project Q)) (forget Q (atStock (packAt Q J.finish (cost f J.word)) b)) :=
    MultiStore.down_run (G := J.graph) (fs := [f]) (B := Q) ht hr
  rw [forget_at hx,forget_at hy] at hu
  exact ⟨_,hu,by rw [List.length_map];exact hn⟩

end VASS.Ordinary.Raw
