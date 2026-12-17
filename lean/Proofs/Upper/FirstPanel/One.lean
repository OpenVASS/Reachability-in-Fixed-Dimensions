import Proofs.Upper.FirstPanel.Central
import Proofs.Upper.FirstPanel.Block
import Proofs.Upper.Potential.Theorem

namespace VASS.Ordinary.Raw.Terminal

open Linear Linear.Ordered Linear.Grouping

variable {d n b s L M B D X : ℕ} {G w u v T : List (Arc d)} {x y : Config d}
  {J U V : Finset (Fin d)} {F : Journey d} {C : Fin n → List (Arc d)}
  {A : Spine d 1 n} {c : ℕ → Row d}


namespace First

def ends (F : Journey d) (k : Fin (1+1)) :=
  if k.val = 0 then F.start.pc else F.finish.pc

def Index (F : Journey d) (J : Finset (Fin d)) (M D : ℕ) (A : Spine d 1 n) :=
  MiddleBasis F.graph J (fun _ => F) (ends F) (fun _ => F.word) M D A

theorem space_one (F : Journey d) :
    jointSpace (fun _ : Fin 1 => F) = cycleSpace F.graph := by
  apply le_antisymm
  · exact iSup_le fun _ => le_rfl
  exact MiddleData.incl (fun _ : Fin 1 => F) 0

theorem data (hd : d ≤ L) (h : Chain.Ready L (.visit F)) (hj : Supported J (cycleSpace F.graph)) :
    MiddleData F.graph J (fun _ => F) (ends F) (fun _ => F.word) (L+1) := by
  obtain ⟨hl,hv,hs,hw,_⟩ := h
  exact ⟨hd.trans (Nat.le_succ _),Nat.succ_pos _,hl.trans (Nat.le_succ _),
    fun a ha i => (hv a ha i).trans (Nat.le_succ _),by rw [space_one];exact hj,
    fun _ => List.Subset.refl _,fun _ => hl.trans (Nat.le_succ _),fun _ => hs,
    fun k => by rw [Subsingleton.elim k 0];rfl,
    fun k => by rw [Subsingleton.elim k 0];exact hw.walk⟩

theorem recorded (h : Index F J M D A) (hw : Run F.graph F.start F.word F.finish) :
    A.Recorded D F.start.stock F.finish.stock 0 0 := by
  intro i
  simp only [Fin.sum_univ_one,Pi.zero_apply,zero_add,sub_zero,hw.effect_eq,add_sub_cancel_left]
  exact h.residue 0 i

theorem original (h : Index F J M D A) (hf : Chain.Ready L (.visit F)) (hs : L ≤ s)
    (c : ℕ → Row d) (E E' : End d) (m t : ℕ) :
    (Panel.mk F A J c D (.fixed m t E E')).Original (History.one F) s 0 := by
  obtain ⟨hl,hv,_,hw,_⟩ := hf
  have hl' := hs.trans (show s ≤ 2^s from Nat.lt_two_pow_self.le)
  refine ⟨by decide, trivial,?_,?_,?_⟩
  · intro i
    simp [Panel.expected,Panel.stock,Panel.left,Sides.movement,History.z,History.one]
  · intro i
    simp [Panel.expected,Panel.stock,Panel.right,Sides.movement,History.z,History.one]
  intro k
  rw [Subsingleton.elim k 0]
  refine ⟨hw,h.cover 0,hl.trans hl',fun a ha i => (hv a ha i).trans hl',?_,?_⟩ <;>
    intro i <;> simp [History.z,History.one]

end First
end VASS.Ordinary.Raw.Terminal
