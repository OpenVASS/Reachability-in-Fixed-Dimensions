import Proofs.Upper.Mixed.Floors

namespace VASS.Ordinary.Raw.Exchange

open Plane Store
variable {d p q r b t L M N T B Q K n m : ℕ} {G H W R w u v c : List (Arc d)}
    {x y z : Config d} {i j : Fin d} {a e : Arc d} {X Y Z : Row d}
    {J : Journey d} {js : List (Journey d)} {bs : List (Arc d)}

open Journey

noncomputable def stored (J : Journey d) (i : Fin d) (K : ℕ) (u : List (Arc d)) : Journey d :=
  ⟨trim J.graph J.start i K,u,up i K J.start,up i K J.finish⟩

theorem erase (hx : x.stock i ≤ K) (a : Stocking d) :
    forget K (atStock (up i K x) a) = atStock x a := by
  have h : control K (up i K x).pc = x.pc := control_pack _ (by simpa using hx)
  exact Config.eq h fun _ => rfl

theorem reduce (hv : BoundUpdates J.graph L) (hi : Live J.graph i)
    (hx : J.start.stock i ≤ K) (hy : J.finish.stock i ≤ K)
    (hw : Run (trim J.graph J.start i K) (up i K J.start) u (up i K J.finish))
    (hl : (trim J.graph J.start i K).length ≤ M) :
    Reduced J (stored J i K u) L M := by
  refine ⟨hw,rfl,rfl,hl,?_,below trim_sub hi,?_⟩
  · exact fun _ he j => hv _ (edge_facts (trim_sub he)).1 j
  rintro a b n ⟨w,ht,hn⟩
  have hh : Run J.graph (forget K (atStock (up i K J.start) a))
      (w.map (project K)) (forget K (atStock (up i K J.finish) b)) :=
    MultiStore.down_run (G := J.graph) (fs := [Eliminate.unit i]) (B := K) trim_sub ht
  rw [erase hx,erase hy] at hh
  exact ⟨_,hh,by rw [List.length_map];exact hn⟩

end VASS.Ordinary.Raw.Exchange
