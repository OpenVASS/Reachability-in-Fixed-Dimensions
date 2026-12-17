import Statements.IntervalRun
import Proofs.Upper.Spine.Theorem
import Proofs.Upper.Side.Theorem
import Proofs.Upper.Depth.Reverse

namespace VASS.Ordinary.Raw.Terminal

open Travel Finset Linear Linear.Ordered

variable {d l r D S P R W T Q H K C p q : ℕ} {G w u v : List (Arc d)}
    {J U : Finset (Fin d)} {x y a b : Stocking d} {s t : List (Stage d)}
    {A : Spine d l r} {c : ℕ → Row d} {z : Fin (l+1) → Stocking d}

namespace Spine

theorem Potential.reverse (hp : A.Potential G c) : A.Potential (back G) c := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  convert (InSpace.zero (A := A.matrix)).sub (hp a (List.mem_reverse.mp ha)) using 1
  funext i
  simp only [Arc.reverse]
  ring

theorem Potential.space (hp : A.Potential G c) (hw : Walk G p w q) :
    InSpace A.matrix (fun i => effect w i - (c q i - c p i)) := by
  induction hw with
  | nil =>
    simp only [effect_nil,sub_self]
    exact InSpace.zero
  | cons ha _ ih =>
    convert (hp _ ha).add ih using 1
    funext i
    rw [effect_cons]
    ring

theorem Valid.fixed (ha : A.Valid G J S) {y : Row d} (h : InSpace A.matrix y)
    {i : Fin d} (hi : i ∉ J) : y i = 0 := by
  obtain ⟨f,hf⟩ := inSpace_iff.mp h
  have hz (b) : A.matrix i b = 0 := (ha.inactive _ _ hi).2 _
  have he := hf i
  simp [hz] at he
  exact_mod_cast he.symm

theorem Potential.value (hp : A.Potential G c) {G' : List (Arc d)} (ha : A.Valid G' J S)
    (hw : Walk G p w q) {i : Fin d} (hi : i ∉ J) : effect w i = c q i - c p i :=
  sub_eq_zero.mp (ha.fixed (hp.space hw) hi)

theorem Floor.legal (hf : Floor J c p x) {G' : List (Arc d)} (ha : A.Valid G' J S)
    (hp : A.Potential G c) (hw : Walk G p w q) : Legal (univ \ J) (fun i => x i) w := by
  rintro u v rfl i hi
  have hj := (mem_sdiff.mp hi).2
  obtain ⟨r,hu,_⟩ := hw.cut
  rw [hp.value ha hu hj]
  exact hf r i hj

theorem Floor.shift (hf : Floor J c p x) (ha : A.Valid G J S)
    (he : InSpace A.matrix (fun i => (y i : ℤ) - x i - (c q i - c p i))) :
    Floor J c q y := by
  intro n i hi
  have := ha.fixed he hi
  have := hf n i hi
  omega

theorem Potential.safe (hp : A.Potential G c) (ha : A.Valid G J S)
    (hf : Floor J c (A.node 0) a) : A.Safe J a := by
  refine ⟨fun k i => (a i : ℤ) + (c (A.node k) i - c (A.node 0) i),
    fun i hi => ⟨by simp,fun k => ⟨?_,?_,?_⟩⟩⟩
  · rw [hp.value ha (ha.paths k) hi]
    dsimp only
    omega
  · intro q w hw
    rw [hp.value ha (hw.mono (ha.sub k)) hi]
    have := hf q i hi
    dsimp only
    omega
  · intro u v e j hj
    obtain rfl := mem_singleton.mp hj
    have h := ha.paths k
    rw [e] at h
    obtain ⟨r,hu,_⟩ := h.cut
    rw [hp.value ha hu hi]
    have := hf r j hi
    dsimp only
    omega

theorem Potential.paths (hp : A.Potential G c) (ha : A.Valid G J S) :
    InSpace A.matrix (fun i => (∑ k, effect (A.path k) i) -
      (c (A.node (Fin.last l)) i - c (A.node 0) i)) := by
  unfold InSpace
  have he := (columnSpace A.matrix).sum_mem (t := univ)
    (f := fun k i => (↑(effect (A.path k) i - (c (A.node k.succ) i -
      c (A.node k.castSucc) i)) : ℚ)) (fun k _ => hp.space (ha.paths k))
  convert he using 1
  funext i
  rw [sum_apply,← Int.cast_sum,sum_sub_distrib,telescoping (fun k => c (A.node k) i)]

end Spine
end VASS.Ordinary.Raw.Terminal
