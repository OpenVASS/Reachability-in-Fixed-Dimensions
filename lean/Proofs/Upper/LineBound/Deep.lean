import Statements.DeepPath
import Proofs.Upper.LineBound.Read
import Proofs.Upper.LineBound.Scale
import Proofs.Upper.DeepLoops.Guards

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

open Bits

def initial (d L : ℕ) := trackSize L + L + groups d L

def adjustedSize (d L : ℕ) :=
  let D := initial d L
  D + major D

theorem level_bound : Wide (fun x => adjustedSize x.dim (2^x.bits)) := by
  have h := Small.bits.exp
  have ht := h.track
  have hg := ((ht.mul h).add (.const 1)).chunk
  have hD := (ht.add h).add hg
  exact hD.add hD.major_size

theorem path_data :
    ∃ a b c, ∀ (d X : ℕ), 6 ≤ X → d ≤ X →
      let L := 2^X
      let B := adjustedSize d L
      let N := X^a
      let V := spanCost d B N
      let M := X^b+X
      B*B*B ≤ 2^N ∧ V*L ≤ 2^(X^c) ∧
        Line.dataSize (V+L) ≤ 2^M ∧ (supportBound d N+1)*M ≤ X^c := by
  have h := level_bound
  have hl := Small.bits.exp
  obtain ⟨a,ha⟩ := ((h.mul h).mul h).bound
  have hn := Small.power a
  have hv := h.span_cost hn
  obtain ⟨b,hb⟩ := (hv.add hl).data.bound
  obtain ⟨u,hu,hu'⟩ := hv.mul hl
  have hm := (Small.power b).add Small.bits
  obtain ⟨c,hc⟩ := hu.pair ((hn.support.add (.const 1)).mul hm)
  refine ⟨a,b,c,?_⟩
  intro d X hX hd L B N V M
  let x : Input := ⟨X,d,hX,hd⟩
  exact ⟨ha x,(hu' x).trans (Chain.Gap.exp_mono (hc x).1),
    (hb x).trans (Chain.Gap.exp_mono (Nat.le_add_right _ _)),(hc x).2⟩

theorem deep_path : DeepPath := by
  obtain ⟨a,b,c,hc⟩ := path_data
  refine ⟨c,?_⟩
  intro d G w x y X R hX hd hl hv hg hw hr hf hx hy
  let L := 2^X
  let D := initial d L
  let B := adjustedSize d L
  let N := X^a
  let V := spanCost d B N
  let M := X^b+X
  obtain ⟨hN,hV,hb,hm⟩ := hc d X hX hd
  obtain ⟨a',u,k,t,hk,ht,hs,he⟩ := path_schedule (D := D) hl hv hg hw.walk hr
    (Nat.le_add_right ..) (Nat.le_add_left ..) (Nat.le_add_right ..) (Nat.le_add_left ..) hN
  have hp : k*L ≤ 2^(X^c) := (Nat.mul_le_mul_right L hk).trans hV
  have hu : Run G x u y := hs.forget.execute hv (fun i => by rw [he];exact hw.effect_eq i)
    (fun i hi => hp.trans (hx i hi)) (fun i hi => hp.trans (hy i hi)) hf
  have hM : X ≤ M := Nat.le_add_left ..
  have hv' : BoundUpdates G (V+L) := fun _ h i => (hv _ h i).trans (Nat.le_add_left ..)
  have hL : ([] : List (Arc d)).length + k ≤ V+L := by
    rw [List.length_nil,zero_add]
    exact hk.trans (Nat.le_add_right ..)
  exact (hs.compact (x := x) (.nil _) hu hL hv' hb (by omega : 0 < M)
    (hd.trans hM)).enlarge ((Nat.mul_le_mul_right M (Nat.succ_le_succ ht)).trans hm)

end VASS.Ordinary.Raw.Plane
