import Proofs.Upper.LineBound.Counted

namespace VASS.Ordinary.Raw.Plane

open Rounding Journey
variable {d p q b t L T B Q N D E R : ℕ} {G H W w u v : List (Arc d)}
    {x y z : Config d} {i j l : Fin d} {J : Journey d} {f : Row d}
    {r m n M k : ℕ} {a c : List (Arc d)}
    {cs ds : List (List (Arc d))} {bs : List (List (List (Arc d)))} {e : Arc d}

open Linear

theorem Counted.divide (h : Counted G f p a q w k t) (hl : G.length ≤ B)
    (hc : Batch G a B cs) (hm : Multiple G a q B cs)
    (ha : Linear.Aligned f (effect cs.flatten)) (N : ℕ) :
    ∃ v b, Counted G f p a q v b (1+t) ∧ b ≤ k+batchCost B ∧
      ∀ i, effect v i = effect w i + (N : ℤ)*effect cs.flatten i := by
  obtain ⟨m,c,h₁,h₂,hr,h₃,he⟩ := hm
  obtain ⟨u,hu,hq⟩ := h.insert (n := N/m) (M := 1) hr (.inr ⟨multiply_aligned ha he,rfl⟩)
  have hs : Usable G a (repeatList cs (N%m)) :=
    Usable.mono hc.2 (repeatList.subset ..)
  obtain ⟨v,hv,ht⟩ := hu.literals hs
  refine ⟨v,_,hv,?_,?_⟩
  · have hn : (repeatList cs (N%m)).length ≤ B*B := by
      rw [repeatList.length]
      exact Nat.mul_le_mul ((Nat.mod_lt _ h₁).le.trans h₂) hc.1
    have := (hs.length hl).trans (Nat.mul_le_mul_right _ hn)
    unfold batchCost
    omega
  · intro i
    rw [ht,hq,he,repeatList.flatten,effect_copies]
    have heq : ((N%m : ℕ) : ℤ) + (m : ℤ)*((N/m : ℕ) : ℤ) = (N : ℤ) := by
      exact_mod_cast Nat.mod_add_div N m
    calc
      _ = effect w i + (((N%m : ℕ) : ℤ) + (m : ℤ)*((N/m : ℕ) : ℤ))*effect cs.flatten i := by ring
      _ = _ := by rw [heq]

theorem Counted.all (h : Counted G f p a q w k t) (hl : G.length ≤ B)
    (s : Finset (Row d)) (hs : ∀ v ∈ s, Available G a q B f v) (n : Row d → ℕ) :
    ∃ u b, Counted G f p a q u b (s.card+t) ∧ b ≤ k + s.card * batchCost B ∧
      ∀ i, effect u i = effect w i + ∑ v ∈ s, (n v : ℤ) * v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨w,k,by simpa using h,by simp,by simp⟩
  | @insert v s hv ih =>
    obtain ⟨u,b,hu,hb,he⟩ := ih (fun _ g => hs _ (Finset.mem_insert_of_mem g))
    obtain ⟨cs,hc,hm,ha,eq⟩ := hs v (Finset.mem_insert_self ..)
    obtain ⟨r,b',hr,hb',he'⟩ := hu.divide hl hc hm ha (n v)
    rw [Finset.card_insert_of_notMem hv,add_comm s.card 1,add_assoc 1 s.card t]
    refine ⟨r,b',hr,?_,?_⟩
    · rw [Nat.add_mul,one_mul];omega
    · intro i
      rw [he',he,eq,Finset.sum_insert hv]
      omega

theorem sparse_aggregate (ha : Walk G p a q) (hl : G.length ≤ B) (hv : BoundUpdates G B)
    (hN : B*B*B ≤ 2^N) (hm : a.length ≤ B) (hc : Batch G a B cs)
    (hb : ∀ t ∈ bs, Batch G a B t ∧ Multiple G a q B t ∧ Linear.Aligned f (effect t.flatten))
    (he : ∀ i, f i = effect a i + effect cs.flatten i + (bs.map fun t => effect t.flatten i).sum) :
    ∃ u k t, k ≤ B*B+B+B+supportBound d N * batchCost B ∧ t ≤ supportBound d N ∧
      Counted G f p a q u k t ∧ effect u = f := by
  classical
  let s := (bs.map fun t => effect t.flatten).toFinset
  have hs : ∀ v ∈ s, Available G a q B f v := by
    intro v h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨h₁,h₂,h₃⟩ := hb _ ht
    exact ⟨t,h₁,h₂,h₃,rfl⟩
  have hbound : ∀ v ∈ s, ∀ i, (v i).natAbs ≤ B*B*B := by
    intro v h
    obtain ⟨t,ht,_,_,rfl⟩ := hs v h
    exact ht.bound hl hv
  obtain ⟨n,hen⟩ := collect (bs := bs) (s := s) (fun t h =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,h,rfl⟩))
  obtain ⟨t,ht,hcard,m,hm'⟩ := few_periods s n N (fun v hv i => (hbound v hv i).trans hN)
  obtain ⟨v,hv',hev⟩ := (Counted.plain ha f).literals (cs := cs) hc.2
  obtain ⟨u,k,hu,hk,heu⟩ := hv'.all hl t (fun _ h => hs _ (ht h)) m
  refine ⟨u,k,t.card+0,hk.trans (Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hcard)),by omega,hu,?_⟩
  · exact Nat.add_le_add (Nat.add_le_add ((Usable.length hc.2 hl).trans
      (Nat.mul_le_mul_right _ hc.1)) hc.1) hm
  · funext i
    rw [heu,hev,he,hen,hm']

end VASS.Ordinary.Raw.Plane
