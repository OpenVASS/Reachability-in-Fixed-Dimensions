import Proofs.Upper.ScanBatch.Select

namespace VASS.Ordinary.Raw.Terminal

open Chain Travel Linear Linear.Ordered Linear.Grouping

variable {d l r X Y P D U L M B E K h s N a b : ℕ} {F : Journey d} {G w : List (Arc d)}
    {H : Space d} {J W V : Finset (Fin d)} {R : ℕ → ℕ}
    {T : Track d l} {C : Spine d l r} {A : Middle d} {c : ℕ → Row d} {t : List (Site d)}

namespace ScanTask

variable {Z : ScanTask d} {p q x y : ℕ}

variable {I : Type} [Fintype I] {Zs : I → ScanTask d}

theorem reserve (hr : StrictMono R) (hv : ∀ i, (Zs i).Valid L (R 0)) (N : ℕ)
    (hn : 0 < N) :
    let n := bandLength d (Fintype.card I) * N
    let U := R n + L
    (∃ i, (Zs i).Drop U) ∨
      ∃ p, p + N ≤ n ∧ ∀ i, ∃ A : Middle d, A.Cut (Zs i).interval (Zs i).left (Zs i).right
        (R p) (R (p+N)) U := by
  intro n U
  let S := fun k => R (k*N)
  have hs : StrictMono S := fun _ _ h => hr (Nat.mul_lt_mul_of_pos_right h hn)
  have hz : S 0 = R 0 := by simp [S]
  rcases run_band (fun i => (Zs i).interval) (fun i => (Zs i).active)
    (fun i => (Zs i).left) (fun i => (Zs i).right) S L hs
    (fun i => ⟨(hv i).used.run,(hv i).used.updates⟩)
    (fun i => ⟨(hv i).left,(hv i).right⟩)
    (by rw [hz];exact fun i => (hv i).first)
    (by rw [hz];exact fun i => (hv i).last) with ⟨i,hi⟩|⟨p,hp,hc⟩
  · exact .inl ⟨i,.inl hi⟩
  right
  refine ⟨p*N,?_,?_⟩
  · rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hp
  intro i
  obtain ⟨A,ha,_⟩ := hc i
  rw [← Nat.succ_mul]
  exact ⟨A,ha⟩

theorem collect (hr : Monotone R) (hn : p + Scan.width d (Fintype.card I*K) ≤ q)
    (h : ∀ i, Scales.Request d p q K (result L U a b R (Zs i))) :
    ∃ x, p ≤ x ∧ x < q ∧ ∀ i, result L U a b R (Zs i) x (x+1) := by
  classical
  let l := (Finset.univ : Finset I).toList
  have hs := Scales.series l (fun i => result L U a b R (Zs i))
    (fun _ _ => shrinks _ _ _ _ hr _) (fun i _ => h i)
  have he : l.length = Fintype.card I := by simp [l]
  obtain ⟨x,y,⟨hx,hy,hw⟩,hv⟩ := hs p q 0 le_rfl le_rfl (by rwa [he,Nat.add_zero])
  have ht := Scan.width_pos d 0
  exact ⟨x,hx,by omega,fun i => shrinks L U a b hr _ le_rfl (by omega) (hv i (by simp [l]))⟩

end ScanTask
end VASS.Ordinary.Raw.Terminal
