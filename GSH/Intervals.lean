module

public import GSH.TrialSize

@[expose] public section

/-!
Successive disjoint blocks, then c+1 consecutive intervals. Any list of
at most c forbidden trials misses an entire interval.
-/

set_option autoImplicit false
namespace GSH.Trial
open Count
variable {Z I C : Type} {M w h j i D n b : Nat}

def beginAt (M w h i : Nat) := (h * blocks M w + i) * span M w

def bandLen (M w : Nat) := blocks M w * span M w

theorem pos_le (M w h i : Nat) :
    h * bandLen M w ≤ beginAt M w h i := by
  rw [bandLen,beginAt,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

theorem pos_lt (e : i < blocks M w) (h : Nat) :
    beginAt M w h i + span M w ≤ (h+1) * bandLen M w := by
  rw [beginAt,bandLen,← Nat.mul_assoc,Nat.add_mul h,Nat.one_mul,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem pos_end (e : i < blocks M w) (p : h < b+1) :
    beginAt M w h i + span M w + 4 ≤ totalSize b M w := by
  apply Nat.add_le_add_right
  apply Nat.le_trans (pos_lt e h)
  rw [bandLen,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ p)

theorem next_pos (M w h : Nat) (e : i < j) :
    beginAt M w h i + span M w ≤ beginAt M w h j := by
  rw [beginAt,beginAt,← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)

theorem free_band (M w : Nat) {f : List Nat} (size : f.length ≤ b) :
    ∃ h, h < b+1 ∧ ∀ j, h * bandLen M w ≤ j → j < (h+1) * bandLen M w → j ∉ f := by
  let r := f.map (fun i => i/bandLen M w)
  have ex : ∃ h, h < b+1 ∧ h ∉ r := by
    apply Classical.byContradiction
    intro no
    have sub : ∀ h ∈ List.range (b+1), h ∈ r :=
      fun h e => Classical.byContradiction fun p => no ⟨h,List.mem_range.mp e,p⟩
    have t := nodup_le List.nodup_range sub
    simp only [r,List.length_map,List.length_range] at t
    omega
  obtain ⟨h,hb,hn⟩ := ex
  exact ⟨h,hb,fun j j1 j2 hj => hn (List.mem_map.mpr ⟨j,hj,Nat.div_eq_of_lt_le j1 j2⟩)⟩

namespace Requests
variable (R : Requests Z I D)

def barren (z : Z) (c : C) (n M w h : Nat) (x : I → C) :=
  ∀ i ∈ List.range (blocks M w), ¬R.success z c n M w (beginAt M w h i) x

def Covers (n b M w : Nat) (x : I → C) :=
  ∀ z c h, h < b+1 → ¬ R.barren z c n M w h x

end Requests

namespace Sample
variable [DecidableEq I] {R : Requests Z I D} (U : Sample R C n)

theorem barren_bound (z : Z) (c : C)
    (hM : M = U.colors.length^D) (ht : startCount M ≤ w) (hs : 4*(n+1) ≤ 2^w)
    (size : n = totalSize b M w) (hh : h < b+1) :
    2^w * cnt U.space (R.barren z c n M w h) ≤ U.space.length := by
  have hm : 0 < M := hM ▸ Nat.pow_pos (List.length_pos_of_mem (U.alphabet U.base))
  have inc : 0 < factor M := Nat.mul_pos (by decide) (Nat.pow_pos hm)
  apply miss_blocks U.colors U.base U.coords U.positive inc
    (r:=List.range (blocks M w)) List.nodup_range
    (fun i => R.success z c n M w (beginAt M w h i))
    (fun i => R.block z M w (beginAt M w h i))
    (fun i _ => R.success_uses z c n M w _) _ _ w List.length_range
  · intro i _ j _ ne x u v
    rcases Nat.lt_or_gt_of_ne ne with e|e
    · exact R.block_sep z (next_pos M w h e) x u v
    · exact R.block_sep z (next_pos M w h e) x v u
  · intro i hi
    have e := pos_end (List.mem_range.mp hi) hh
    exact U.block_bound z c hM ht hs (by omega)

theorem covering (zl : List Z) (hz : ∀ z, z ∈ zl)
    (hM : M = U.colors.length^D) (ht : startCount M ≤ w) (hs : 4*(n+1) ≤ 2^w)
    (size : n = totalSize b M w) (few : zl.length * U.colors.length * (b+1) < 2^w) :
    ∃ x : I → C, R.Covers n b M w x := by
  let ps := pairs (pairs zl U.colors) (List.range (b+1))
  let P (p : (Z × C) × Nat) (x : I → C) := R.barren p.1.1 p.1.2 n M w p.2 x
  have less : ps.length < 2^w := by simpa [ps,pairs_len] using few
  have rare (p : (Z × C) × Nat) (hp : p ∈ ps) : 2^w * cnt U.space (P p) ≤ U.space.length :=
    U.barren_bound _ _ hM ht hs size (List.mem_range.mp (pairs_mem.mp hp).2)
  obtain ⟨x,_,ok⟩ := cnt_exists_many less U.positive rare
  refine ⟨x,fun z c h hb => ok ((z,c),h) ?_⟩
  exact pairs_mem.mpr ⟨pairs_mem.mpr ⟨hz z,U.alphabet c⟩,List.mem_range.mpr hb⟩

end Sample

theorem covering {R : Requests Z I D} (zl : List Z) (hz : ∀ z, z ∈ zl)
    (cl : List C) (hc : ∀ c, c ∈ cl) (d : C)
    (hM : M = cl.length^D) (ht : startCount M ≤ w) (hs : 4*(n+1) ≤ 2^w)
    (size : n = totalSize b M w) (few : zl.length * cl.length * (b+1) < 2^w) :
    ∃ x : I → C, R.Covers n b M w x := by
  classical
  let js := List.range (n+1)
  let all := zl.flatMap (fun z => js.flatMap (fun j => js.flatMap (fun k => R.cells z j k)))
  obtain ⟨l,hl,_,e⟩ := thin all
  have f (z : Z) (j k : Nat) (hj : j ≤ n) (hk : k ≤ n) (i : I)
      (hi : i ∈ R.cells z j k) : i ∈ l :=
    (e i).mpr (List.mem_flatMap.mpr ⟨z,hz z,List.mem_flatMap.mpr
      ⟨j,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),hi⟩⟩⟩)
  let U : Sample R C n := ⟨cl,d,hc,l,hl,f⟩
  exact U.covering zl hz hM ht hs size few

end GSH.Trial
