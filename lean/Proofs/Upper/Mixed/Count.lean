import Proofs.Upper.Mixed.Names
import Proofs.Upper.Mixed.Bridges

namespace VASS.Ordinary.Raw.Exchange

open Plane Store
variable {d p q r b t L M N T B Q K n m : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

def count (L : ℕ) := L * (L*(radius L*L)+(radius L+1)*radius L) + 1

theorem limited (hx : J.start.stock i ≤ K) (hl : Limited J.graph J.start J.word i B)
    (he : w.map (project K) = J.word) :
    Limited (trim J.graph J.start i K) (up i K J.start) w i B := by
  rintro u v z rfl hu
  have ht : Valid (Eliminate.unit i) K (up i K J.start) :=
    value_pack _ (by simpa using hx)
  have hg := (Store.backward (hu.mono trim_sub) ht).2.1
  have hh : forget K (up i K J.start) = J.start :=
    forget_lift (x := J.start) (f := Eliminate.unit i) (by simpa using hx)
  rw [hh] at hg
  exact hl _ (v.map (project K)) (forget K z) (by rw [← List.map_append,he]) hg

theorem bridge_count (hs : J.instanceOf.stronglyConnected) (hf : Paid J)
    (hd : d ≤ L) (hl : J.graph.length ≤ L) (hv : BoundUpdates J.graph L)
    (hi : BothSigns J.graph i) (hx : J.start.stock i ≤ K)
    (hk : B + radius L*L ≤ K)
    (hw : Run (trim J.graph J.start i K) (up i K J.start) w y)
    (hb : Limited (trim J.graph J.start i K) (up i K J.start) w i B)
    (hr : ComponentRoute (trim J.graph J.start i K) (up i K J.start) w y js bs) :
    js.length ≤ count L := by
  classical
  let Q := (J.graph.map Arc.src).toFinset
  let M := radius L
  let S := bs.toFinset
  have h (a : ↥S) :
      ∃ z, ∃ k : Name d (M*L) M, Point J i K z ∧ z.pc = a.val.src ∧
        z.stock i ≤ B ∧ control K z.pc ∈ Q ∧ Named J.graph i K (M*L) M z k := by
    have ha := List.mem_toFinset.mp a.property
    obtain ⟨s,t,z,eq,hu,hp⟩ := bridge_source hw (hr.itinerary.bridges ha)
    have he : project K a.val ∈ J.graph := (edge_facts (trim_sub (hr.bridges ha))).1
    have hc : (project K a.val).src = control K z.pc := by rw [hp];rfl
    have ht : J.instanceOf.control (control K z.pc) := .inr (.inr ⟨_,he,.inl hc.symm⟩)
    obtain ⟨k,hn⟩ := name hs hl hv hi ht (M*L)
    exact ⟨z,k,⟨_,hu.mono trim_sub⟩,hp,hb _ _ _ eq hu,
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,he,hc⟩),hn⟩
  choose z k hz hp hb' hc hn using h
  let key : ↥S → ↥Q × Name d (M*L) M := fun a => (⟨_,hc a⟩,k a)
  have hinj : Function.Injective key := by
    intro a b e
    have ht : control K (z a).pc = control K (z b).pc := congrArg (fun x => x.1.val) e
    have he : k a = k b := congrArg Prod.snd e
    have hm := Named.same hs hf hv hi hx (hz a) (hz b) (hb' a) (hb' b) hk ht
      (hn a) (he.symm ▸ hn b)
    rw [hp,hp] at hm
    have ha := List.mem_toFinset.mp a.property
    have hb := List.mem_toFinset.mp b.property
    exact Subtype.ext (bridge_eq hw.walk (hr.itinerary.bridges ha) (hr.itinerary.bridges hb)
      (hr.separates _ ha) (hr.separates _ hb) hm)
  have ht := Fintype.card_le_of_injective key hinj
  simp only [Name,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe,
    S,List.toFinset_card_of_nodup hr.distinct] at ht
  have hq : Q.card ≤ J.graph.length := by simpa [Q] using List.toFinset_card_le (J.graph.map Arc.src)
  rw [hr.length]
  exact Nat.succ_le_succ (ht.trans (Nat.mul_le_mul (hq.trans hl)
    (Nat.add_le_add (Nat.mul_le_mul_right _ hd) le_rfl)))

end VASS.Ordinary.Raw.Exchange
