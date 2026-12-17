import Proofs.Upper.Walk
import Statements.Upper
import Proofs.Complexity.Bounds

/-! Adding an unused coordinate preserves the exact length of every
witness. The elementary enlargement is uniform in the dimension. -/

namespace VASS.Ordinary

variable {d : ℕ}

def Config.extend (x : Config d) : Config (d+1) := ⟨x.pc,Fin.cons 0 x.stock⟩
def Config.drop (x : Config (d+1)) : Config d := ⟨x.pc,fun i => x.stock i.succ⟩
def Arc.extend (a : Arc d) : Arc (d+1) := ⟨a.src,a.dst,Fin.cons 0 a.change⟩
def Arc.drop (a : Arc (d+1)) : Arc d := ⟨a.src,a.dst,fun i => a.change i.succ⟩

@[simp] theorem Config.drop_extend (x : Config d) : x.extend.drop = x := by
  apply Config.eq rfl
  simp [drop,extend]

@[simp] theorem Arc.drop_extend (a : Arc d) : a.extend.drop = a := by
  cases a
  simp [drop,extend]

def Instance.extend (A : Instance d) : Instance (d+1) :=
  ⟨A.source.extend,A.target.extend,A.graph.map Arc.extend⟩

theorem Arc.Fires.extend {a : Arc d} {x y : Config d} (h : a.Fires x y) :
    a.extend.Fires x.extend y.extend := by
  refine ⟨h.1,h.2.1,Fin.cases ?_ ?_⟩
  · simp [Config.extend,Arc.extend]
  · intro i
    simpa [Config.extend,Arc.extend] using h.2.2 i

theorem Arc.Fires.drop {a : Arc (d+1)} {x y : Config (d+1)} (h : a.Fires x y) :
    a.drop.Fires x.drop y.drop :=
  ⟨h.1,h.2.1,fun i => h.2.2 i.succ⟩

theorem Instance.extend_short (A : Instance d) (n : ℕ) :
    Short A.extend n ↔ Short A n := by
  constructor
  · rintro ⟨w,h,hw⟩
    have e : ∀ b ∈ A.extend.graph, Arc.drop b ∈ A.graph := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
      simpa using ha
    have r := h.map Config.drop Arc.drop e (fun _ _ _ _ f => f.drop)
    exact ⟨_,by simpa [Instance.extend] using r,by simpa using hw⟩
  · rintro ⟨w,h,hw⟩
    exact ⟨_,h.map Config.extend Arc.extend
      (fun b hb => List.mem_map.mpr ⟨b,hb,rfl⟩) (fun _ _ _ _ f => f.extend),
      by simpa using hw⟩

theorem Instance.extend_reachable (A : Instance d) :
    Reachable A.extend ↔ Reachable A := by
  constructor
  · rintro ⟨w,h⟩
    exact ((A.extend_short w.length).mp ⟨w,h,le_rfl⟩).reachable
  · rintro ⟨w,h⟩
    exact ((A.extend_short w.length).mpr ⟨w,h,le_rfl⟩).reachable

theorem Config.size_extend (x : Config d) : x.extend.size = x.size + 1 := by
  simp [Config.size,Config.extend,Fin.sum_univ_succ]
  omega

theorem Arc.size_extend (a : Arc d) : a.extend.size = a.size + 2 := by
  simp [Arc.size,Arc.extend,Fin.sum_univ_succ]
  omega

theorem Instance.size_extend (A : Instance d) :
    A.extend.size = A.size + 2*A.graph.length + 3 := by
  have e : ∀ g : List (Arc d), ((g.map Arc.extend).map Arc.size).sum =
      (g.map Arc.size).sum + 2*g.length := by
    intro g
    induction g with
    | nil => simp
    | cons a g ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,ih,Arc.size_extend]
      omega
  simp only [Instance.size,Instance.extend,List.length_map,Config.size_extend,e]
  omega

theorem elementary_mono (c : ℕ) : Monotone (elementary c) :=
  fun _ _ h => iterate_nat_mono (F_mono 2) c (Nat.add_le_add_right h c)

theorem elementary_step (c n : ℕ) : F 2 (elementary c n) ≤ elementary (c+1) n :=
  pad_step 3 c n

theorem elementary_ge (c n : ℕ) : n+c ≤ elementary c n := pad_ge 3 c n

theorem elementary_pad {s t : ℕ} (h : t ≤ 3*s+3) (c : ℕ) :
    elementary c t ≤ elementary (c+4) s := by
  unfold elementary
  rw [Function.iterate_add_apply]
  apply iterate_nat_mono (F_mono _)
  have e := F_two_square (s+(c+4))
  have h₁ : 3 ≤ s+(c+4)+1 := by omega
  have h₂ := Nat.mul_le_mul_right (s+(c+4)+1) h₁
  exact le_trans (show t+c ≤ F 2 (s+(c+4)) by omega)
    (iterate_nat_le (le_F 2) (by decide : 1 ≤ 4) (s+(c+4)))

/-- The even-dimensional claim gives the unrestricted ceiling
for both parities, including the five-counter case. -/
theorem EvenBound.ceiling (h : EvenBound) : CeilingBound := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c+4,fun d A hd ha => ?_⟩
  unfold allCases at hd
  by_cases hp : d % 2 = 0
  · have h₀ := hc d A (by unfold evenCase;omega) ha
    rw [show ceilingIndex d = floorIndex d by unfold floorIndex ceilingIndex;omega]
    exact h₀.mono (F_mono _ (elementary_pad (by omega) c))
  · apply (A.extend_short _).mp
    have h₀ := hc (d+1) A.extend (by unfold evenCase;omega) (A.extend_reachable.mpr ha)
    have he : A.extend.size ≤ 3*A.size+3 := by
      rw [A.size_extend]
      unfold Instance.size
      omega
    exact h₀.mono (F_mono _ (elementary_pad he c))

end VASS.Ordinary
