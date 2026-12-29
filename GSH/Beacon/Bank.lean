module

public import GSH.Mix.Residues
public import GSH.Mix.Addresses
public import GSH.Fields

@[expose] public section

/-!
Residue sets on finite indices. At every step the only restriction
on the order, in addition to a chosen local predicate, is that it
be coprime to the positive product of all preceding orders.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues
open scoped Classical
noncomputable section
variable {A H : Type} {N : H → Int} {P : Int}

structure Fresh (N : H → Int) (P : Int) where
  code : H
  pos : 0<N code
  cop : Coprime P (N code)

abbrev Generate {H : Type} (N : H → Int) := ∀ P, 0<P → Nonempty (Fresh N P)

structure Bank (A : Type) {H : Type} (N : H → Int) (P : Int) where
  pick : A → H
  size : Int
  pos : 0<size
  cop : Coprime P size
  divisor : ∀ i, N (pick i) ∣ size
  solve : ∀ f : A → Int, ∃ t, ∀ i, t%N (pick i)=f i%N (pick i)

theorem bank (h : Listed A) (gen : Generate N) (hp : 0<P) :
    Nonempty (Bank A N P) := by
  obtain ⟨l,full⟩ := h
  suffices aux : ∀ (s : List A) (p : Int), 0<p → ∃ (b : A → H) (m : Int),
      0<m ∧ Coprime p m ∧ (∀ i∈s, N (b i) ∣ m) ∧
      ∀ f : A → Int, ∃ t, ∀ i∈s, t%N (b i)=f i%N (b i) by
    obtain ⟨b,m,pos,cop,div,sol⟩ := aux l P hp
    refine ⟨b,m,pos,cop,fun i => div i (full i),?_⟩
    intro f
    obtain ⟨t,ok⟩ := sol f
    exact ⟨_,fun i => ok i (full i)⟩
  intro s
  induction s with
  | nil =>
    intro p a
    obtain ⟨u⟩ := gen p a
    exact ⟨fun _ => u.code,1,by decide,⟨0,1,by simp⟩,by simp,fun _ => ⟨0,by simp⟩⟩
  | cons x l ih =>
    intro p a
    obtain ⟨u⟩ := gen p a
    obtain ⟨b,m,pos,cop,div,sol⟩ := ih _ (Int.mul_pos a u.pos)
    have co := (cop.symm.part (Int.dvd_mul_left _ _)).symm
    have prev := (cop.symm.part (Int.dvd_mul_right _ _)).symm
    refine ⟨fun i => if i=x then u.code else b i,_,Int.mul_pos u.pos pos,u.cop.product prev,?_,?_⟩
    · intro i hi
      dsimp only
      by_cases eq : i=x
      · rw [ite_eq_left eq];exact Int.dvd_mul_right _ _
      · rw [ite_eq_right eq]
        exact Int.dvd_trans (div i ((List.mem_cons.mp hi).resolve_left eq)) (Int.dvd_mul_left _ _)
    · intro f
      obtain ⟨v,old⟩ := sol f
      obtain ⟨t,here,there⟩ := co.crt (f x) v
      refine ⟨t,?_⟩
      intro i hi
      dsimp only
      by_cases eq : i=x
      · subst i; rw [ite_eq_left rfl]; exact here
      · rw [ite_eq_right eq]
        have mem := (List.mem_cons.mp hi).resolve_left eq
        exact (down there (div i mem)).trans (old i mem)

def Large (k : Int) := {m : Int // k<m}

theorem large (k : Int) : Generate (fun m : Large k => m.val) := by
  intro p a
  let j : Int := max 1 k
  have : j≤j*p := by
    have h := Int.mul_le_mul_of_nonneg_left (show 1≤p by omega) (show 0≤j by omega)
    rwa [Int.mul_one] at h
  refine ⟨⟨j*p+1,by omega⟩,by change 0<j*p+1; omega,⟨-j,1,?_⟩⟩
  change -j*p+1*(j*p+1)=1
  rw [Int.neg_mul,Int.one_mul];omega

theorem lower {b : Bank A N P} (i : A) {k : Int} (hi : k<N (b.pick i)) : k<b.size :=
  Int.lt_of_lt_of_le hi (Int.le_of_dvd b.pos (b.divisor i))

end
end GSH.Beacon
