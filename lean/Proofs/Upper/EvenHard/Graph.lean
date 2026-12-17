import Proofs.Upper.EvenHard.Count

/-! A rendered singleton varies only in its two control names.
The full signed update vector is constant at that leaf. Concatenation
and bounded traversal preserve the order of the resulting bit stream. -/

namespace VASS.Ordinary.EvenMachine

open Numerical

variable {X : Type} {k d : ℕ} {V : (X → ℕ) → Prop}
    {g : X → Graph (Fin d)}

private def edgeStream (G : Graph (Fin d)) : Word :=
  sequence edge (G.map Edge.arc)

private theorem stream_append (G H : Graph (Fin d)) :
    edgeStream (G ++ H) = edgeStream G ++ edgeStream H := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    change edge e.arc ++ edgeStream (G ++ H) = (edge e.arc ++ edgeStream G) ++ edgeStream H
    rw [ih,List.append_assoc]

private theorem stream_concat (G : ℕ → Graph (Fin d)) (n : ℕ) :
    edgeStream (concat G n) = concat (fun j => edgeStream (G j)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [concat,stream_append,ih,concat]

private theorem written_stream
    (bits : ∀ {Y : Type} {U : (Y → ℕ) → Prop} {f : Y → ℕ},
      Computes k U f → Written k U (fun y => magnitude (f y)))
    (h : Render k d V g) : Written k V (fun x => edgeStream (g x)) := by
  induction h with
  | nil => exact .const []
  | edge op ha hb =>
    simp only [edgeStream,List.map_cons,List.map_nil,sequence,List.append_nil,edge,Edge.arc]
    exact ((bits ha).append (bits hb)).append (.const (vector signed d op.change))
  | append _ _ ha hb =>
    simp only [stream_append]
    exact ha.append hb
  | over hn _ ih =>
    simp only [stream_concat]
    exact Written.over hn ih

theorem written_instance
    (bits : ∀ {Y : Type} {U : (Y → ℕ) → Prop} {f : Y → ℕ},
      Computes k U f → Written k U (fun y => magnitude (f y)))
    (h : Render k d V g) :
    Written k V (fun x => pack (ordinaryInstance (g x))) := by
  simp only [pack,ordinaryInstance,List.length_map]
  exact (((written_headers h).append (.const _)).append (.const _)).append
    (written_stream bits h)

end VASS.Ordinary.EvenMachine
