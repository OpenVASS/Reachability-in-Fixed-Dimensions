import Proofs.Upper.Axes.Bridge

/-! Join the independently chosen access words by the corrected
walk. The original traversal is used solely for its control path
and displacement modulo the common modulus. -/

namespace VASS.Ordinary.Axis

variable {d V D L K : ℕ} {A : Instance d}

def width (A : Instance d) (D : ℕ) := (Depth.controls A.graph).card*D^d

def depth (A : Instance d) (D L : ℕ) :=
  2^A.size*L + 2*(2^A.size*width A D)

def total (A : Instance d) (D L K : ℕ) :=
  K+(d*((K+1)*2^A.size+2^A.size*width A D)*L+width A D)+K

theorem end_bound {v : List (Arc d)} {y : Config d} (hv : Run A.graph y v A.target)
    (hl : v.length ≤ K) : Linear.Bounded ((K+1)*2^A.size) y.stock := by
  intro i
  have h₁ := hv.reverse.stock_le i (2^A.size) (fun a ha => (Depth.data_back A a ha).2 i)
  have h₂ := A.endpoint_lt A.target_le i
  rw [back_length] at h₁
  rw [Nat.succ_mul]
  have := Nat.mul_le_mul_right (2^A.size) hl
  omega

theorem join (hr : Reachable A) (hd : 0 < D) (ha : Axis A.graph A.source.pc D L)
    (he : Access.ClosedEnds A D (depth A D L) K) :
    Short A (total A D L K) := by
  obtain ⟨w,hw⟩ := hr
  obtain ⟨⟨u,x,hu,hp,hn,hx,hl⟩,v,y,hv,hq,hm,hy,hv'⟩ := he
  have hc := Aligned.access hw hu hv hp hq hn hm
  have h₀ : Axis A.graph x.pc D L := by rwa [hp]
  have h₁ : Depth.Deep (2^A.size*L) x := fun i => (Nat.le_add_right _ _).trans (hx i)
  have h₂ : Linear.Bounded ((K+1)*2^A.size) x.stock := fun i =>
    (A.stock_bound hu i).trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hl))
  obtain ⟨t,ht,ht'⟩ := bridge _ _ _ _ _ _ _ _ (Depth.data A) hd h₀ hc h₁ hy h₂
    (end_bound (A := A) hv hv')
  refine ⟨(u++t)++v,(hu.append ht).append hv,?_⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add hl ht') hv'

end VASS.Ordinary.Axis
