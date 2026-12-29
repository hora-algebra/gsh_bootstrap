module

public import GSH.Pilot.Launch
public import GSH.Mix.LongLift
public import GSH.Mix.Powers
public import GSH.Mix.Guards

@[expose] public section

/-!
Independent moduli for the private displacement registers.
No estimates on the distribution of primes are required.
-/
set_option autoImplicit false
namespace GSH.Pilot
open Mix Mix.Residues
variable {I : Type} {U W d : Int}

theorem distinct (h : Listed I) : ∃ l : List I, l.Nodup ∧ ∀ i, i∈l := by
  classical
  obtain ⟨l,a⟩ := h
  have sub (l : List I) : ∃ r : List I, r.Nodup ∧ ∀ i, i∈l → i∈r := by
    induction l with
    | nil => exact ⟨[],by simp,by simp⟩
    | cons x l ih =>
      obtain ⟨r,d,e⟩ := ih
      by_cases h : x∈r
      · exact ⟨r,d,fun i q => (List.mem_cons.mp q).elim (fun w => w ▸ h) (e i)⟩
      refine ⟨x::r,List.nodup_cons.mpr ⟨h,d⟩,?_⟩
      intro i b
      exact List.mem_cons.mpr ((List.mem_cons.mp b).imp_right (e i))
  obtain ⟨v,b,c⟩ := sub l
  exact ⟨v,b,fun i => c _ (a i)⟩

theorem larger (p : 0<U) (d : Int) : ∃ w, d<w ∧ 0<w ∧ Coprime U w := by
  let c := max d 1
  have a := Int.mul_le_mul_of_nonneg_right (show 1≤U by omega) (show 0≤c by unfold c;omega)
  rw [Int.one_mul] at a
  have b : d≤c := Int.le_max_left ..
  have h : 1≤c := Int.le_max_right ..
  exact ⟨c*U+1,by rw [Int.mul_comm];omega,by rw [Int.mul_comm];omega,
    ⟨-c,1,by rw [Int.neg_mul,Int.one_mul];omega⟩⟩

theorem privateOrders (u : 0<U) (d : Int) (l : List I) (h : l.Nodup) :
    ∃ m : I → Int, (∀ i, i∈l → d<m i ∧ 0<m i ∧ Coprime U (m i)) ∧
      l.Pairwise (fun i j => Coprime (m i) (m j)) := by
  classical
  induction l with
  | nil => exact ⟨fun _ => 1,by simp,by simp⟩
  | cons x t ih =>
    obtain ⟨e,b⟩ := List.nodup_cons.mp h
    obtain ⟨m,s,v⟩ := ih b
    have p := mulAll.positive (r:=m) (l:=t) (fun i a => (s i a).2.1)
    obtain ⟨w,y,z,c⟩ := larger (Int.mul_pos u p) d
    let a := fun i => if i=x then w else m i
    have atX : a x=w := by simp [a]
    have old (i : I) (hi : i∈t) : a i=m i :=
      ite_eq_right (show i≠x from fun h => e (h ▸ hi))
    refine ⟨a,?_,List.pairwise_cons.mpr ⟨?_,?_⟩⟩
    · intro i h
      rcases List.mem_cons.mp h with eq|mem
      · subst i
        rw [atX]
        exact ⟨y,z,(c.symm.part (Int.dvd_mul_right ..)).symm⟩
      rw [old i mem]
      exact s i mem
    · intro i hi
      rw [atX,old i hi]
      exact c.symm.part (Int.dvd_trans (mulAll.factor hi) (Int.dvd_mul_left ..))
    · apply v.imp_of_mem
      intro i j i₀ j₀ root
      rw [old i i₀,old j j₀]
      exact root

theorem addresses (h : Listed I) (p : 0<U) {g : Int} (zero : 0≤g) :
    ∃ b : Addresses.Book I, b.gap=g ∧ 0<b.order ∧ Coprime U b.order := by
  obtain ⟨l,e⟩ := h
  obtain ⟨rank,bound,injection⟩ := Keys.numbering l
  obtain ⟨m,large,q,c⟩ := larger p (10*((g+1)*10^l.length))
  exact ⟨Addresses.powers rank (fun i j => injection _ _ (e i) (e j))
    (fun x => Nat.le_of_lt (bound x (e x))) zero (by omega : g<g+1)
    (Int.le_of_lt large),rfl,q,c⟩

end GSH.Pilot
