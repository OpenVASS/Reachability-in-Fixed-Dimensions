import Proofs.Upper.Linear.Split

/-! A small inhomogeneous remainder plus a bounded generating set
of nonnegative integral kernel vectors. No assumption on the rank. -/

namespace VASS.Linear

variable {I J : Type} [Fintype I] [Fintype J] {A : J → I → ℤ} {M : ℕ}

def Piece (A : J → I → ℤ) (B : ℕ) (x : I → ℕ) :=
  Bounded B x ∧ Kernel A x ∧ ∃ i, 0 < x i

private theorem decompose_aux (h : Fits M A) (x : I → ℕ) (hx : SmallReadings M A x) :
    let B := box (Fintype.card I) (Fintype.card J) M
    ∃ (r : I → ℕ) (vs : List (I → ℕ)),
      Bounded B r ∧ (∀ j, read (A j) r = read (A j) x) ∧
      (∀ v ∈ vs, Piece A B v) ∧
      (∀ i, x i = r i + (vs.map (fun v => v i)).sum) ∧
      (Kernel A x → ∀ i, r i = 0) := by
  classical
  let B := box (Fintype.card I) (Fintype.card J) M
  by_cases hb : ∀ i, x i ≤ B
  · by_cases hp : Kernel A x ∧ ∃ i, 0 < x i
    · refine ⟨fun _ => 0,[x],fun i => Nat.zero_le _,?_,?_,?_,fun _ _ => rfl⟩
      · intro j
        rw [hp.1 j,read_zero]
      · intro v hv
        obtain rfl := List.mem_singleton.mp hv
        exact ⟨hb,hp⟩
      · intro i;simp
    · refine ⟨x,[],hb,fun _ => rfl,by simp,by simp,?_⟩
      intro h k
      exact Nat.eq_zero_of_not_pos (fun hk => hp ⟨h,k,hk⟩)
  · push Not at hb
    obtain ⟨i,hi⟩ := hb
    obtain ⟨u,v,hs,hu,hv,hp⟩ := split_large h hx
    obtain ⟨hiu,hiv⟩ := hp i hi
    have hu' : SmallReadings M A u := fun j => by rw [hu j];simp
    have hv' : SmallReadings M A v := fun j => by rw [hv j];exact hx j
    have hs₁ : ∑ j, u j < ∑ j, x j := by
      apply Finset.sum_lt_sum
      · intro j _;rw [hs j];omega
      · exact ⟨i,Finset.mem_univ i,by rw [hs i];omega⟩
    have hs₂ : ∑ j, v j < ∑ j, x j := by
      apply Finset.sum_lt_sum
      · intro j _;rw [hs j];omega
      · exact ⟨i,Finset.mem_univ i,by rw [hs i];omega⟩
    obtain ⟨a,us,_,_,h₁,hu₁,ha⟩ := decompose_aux h u hu'
    obtain ⟨b,vs,hb,he,h₂,hv₂,hb'⟩ := decompose_aux h v hv'
    refine ⟨b,us ++ vs,hb,fun j => (he j).trans (hv j),?_,?_,?_⟩
    · intro w hw
      exact (List.mem_append.mp hw).elim (h₁ w) (h₂ w)
    · intro j
      rw [hs j,hu₁ j,hv₂ j,ha hu j,List.map_append,List.sum_append]
      omega
    · exact fun hk => hb' (fun j => (hv j).trans (hk j))
termination_by ∑ i, x i

theorem decomposition : Decomposition := by
  intro I J _ _ M A x h hx
  obtain ⟨r,vs,hr,he,hv,hs,_⟩ := decompose_aux h x hx
  exact ⟨r,vs,hr,he,hv,hs⟩

/-- Small solutions can be chosen below a given solution, coordinatewise. -/
theorem small_solution (h : Fits M A) {x : I → ℕ} (hx : SmallReadings M A x) :
    ∃ r : I → ℕ, Bounded (box (Fintype.card I) (Fintype.card J) M) r ∧
      (∀ j, read (A j) r = read (A j) x) ∧ ∀ i, r i ≤ x i := by
  obtain ⟨r,vs,hr,he,_,hs⟩ := decomposition M A x h hx
  exact ⟨r,hr,he,fun i => by rw [hs i];omega⟩

theorem direction_at (h : Fits M A) {x : I → ℕ} (hx : SmallReadings M A x)
    {i : I} (hi : box (Fintype.card I) (Fintype.card J) M < x i) :
    ∃ v : I → ℕ, Bounded (box (Fintype.card I) (Fintype.card J) M) v ∧
      Kernel A v ∧ 0 < v i ∧ ∀ j, v j ≤ x j := by
  obtain ⟨r,vs,hr,_,hv,hs⟩ := decomposition M A x h hx
  have hp : ∃ v ∈ vs, 0 < v i := by
    by_contra! e
    have he : (vs.map fun v => v i).sum = 0 :=
      List.sum_eq_zero (fun _ hg => by
        obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hg
        exact Nat.eq_zero_of_le_zero (e v hv))
    have := hs i
    have := hr i
    omega
  obtain ⟨v,hv',hp⟩ := hp
  refine ⟨v,(hv v hv').1,(hv v hv').2.1,hp,fun j => ?_⟩
  rw [hs j]
  apply le_trans _ (Nat.le_add_left _ _)
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (f := fun u => u j) hv')

end VASS.Linear
