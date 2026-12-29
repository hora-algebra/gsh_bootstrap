module

public import GSH.High.Words
public import GSH.Mix.Markers

@[expose] public section

/-!
A rotation-invariant representative for every two-sided string.
The construction needs no effective ordering on the alphabet.
All later uses restrict the representative to finitely many
necklaces.
-/
set_option autoImplicit false
namespace GSH.Orbit
open Mix.Period High
noncomputable section
variable {A : Type} {q i j : Int} {f h : Line A}

def orbit (f h : Line A) := ∃ j, shift f j=h

theorem self (f : Line A) : orbit f f :=
  ⟨0,by funext x; simp [shift]⟩

theorem trans (f : Line A) (i j : Int) : shift (shift f i) j=shift f (i+j) := by
  funext x
  simp only [shift,Int.add_assoc]

theorem translate (f : Line A) (i : Int) : orbit (shift f i)=orbit f := by
  funext h
  apply propext
  constructor
  · rintro ⟨j,e⟩
    exact ⟨i+j,(trans f i j).symm.trans e⟩
  · rintro ⟨j,e⟩
    exact ⟨j-i,by rw [trans,show i+(j-i)=j by omega,e]⟩

def canon (f : Line A) := Classical.choose (show ∃ h, orbit f h from ⟨f,self f⟩)

theorem static (f : Line A) (i : Int) : canon (shift f i)=canon f := by
  unfold canon
  congr 1
  exact translate f i

theorem known (f : Line A) : orbit f (canon f) :=
  Classical.choose_spec (show ∃ h, orbit f h from ⟨f,self f⟩)

def origin (f : Line A) := Classical.choose (known f)

theorem based (f : Line A) : shift f (origin f)=canon f :=
  Classical.choose_spec (known f)

theorem primitive (p : Least q f) (i : Int) : Least q (shift f i) := by
  refine ⟨p.1,p.2.1.translate _,?_⟩
  intro u h e
  apply p.2.2 _ h
  intro y
  have a := e (y-i)
  unfold shift at a
  rw [show i+(y-i+u)=y+u by omega,show i+(y-i)=y by omega] at a
  exact a

theorem canonical (p : Least q f) : Least q (canon f) := by
  rw [←based]
  exact primitive p _

theorem coord (p : Least q f) (e : shift f i=shift f j) : i%q=j%q := by
  suffices q∣i-j from Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd this)
  apply p.divides
  intro x
  have a := congrFun e (x-j)
  unfold shift at a
  rw [show i+(x-j)=x+(i-j) by omega,show j+(x-j)=x by omega] at a
  exact a

theorem transport (p : Least q f) (z : Int) :
    (z+origin (shift f z))%q=origin f%q := by
  apply coord p
  rw [←trans,based,based,static]

def phase (select : Int → Line A → Int) (q : Int) (f : Line A) :=
  (origin f+select q (canon f))%q

theorem covariance (select : Int → Line A → Int) (p : Least q f) (z : Int) :
    phase select q (shift f z)=(phase select q f-z)%q := by
  simp only [phase,static]
  have a := transport p z
  rw [Int.sub_emod,Int.emod_emod,←Int.sub_emod,
    show origin f+select q (canon f)-z=origin f-z+select q (canon f) by omega]
  apply Mix.Residues.congr_add _ rfl
  rw [Int.sub_emod,←a,←Int.sub_emod]
  congr 1
  omega

def code (select : Int → Line A → Int) (q : Nat) (f : Line A) :=
  (phase select q f).toNat

theorem range (select : Int → Line A → Int) (q : Nat) (f : Line A) (p : 0<q) :
    code select q f<q := by
  have := Int.emod_lt_of_pos (origin f+select q (canon f)) (by omega : 0<(q:Int))
  unfold code phase
  omega

theorem code_phase (select : Int → Line A → Int) {q : Nat}
    (p : Least q f) :
    (code select q f:Int)=phase select q f :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt p.1))

theorem code_covariance (select : Int → Line A → Int) {q : Nat}
    (p : Least q f) (z : Int) :
    (code select q (shift f z) : Int)%q=((code select q f:Int)-z)%q := by
  rw [code_phase _ (primitive p z),code_phase _ p,covariance _ p z,Int.emod_emod]

end
end GSH.Orbit

