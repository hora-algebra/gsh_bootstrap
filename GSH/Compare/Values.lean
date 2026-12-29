module

public import GSH.LowPulse.Address

@[expose] public section

/-!
A single nonnegative pair suffices for both comparisons.
Writing h=4000000, its left indices are 0,1,3,9 and its
right intervals are [0,2),[4,5),[6,11),[12,18) in units h.
Translating the two sides in opposite directions produces
the signed disjoint pair in the very same radix.
-/
set_option autoImplicit false
namespace GSH.Compare
variable {x y z u v w r s t b m : Int}

def B : Int := 108000000
def far : Int := 80000000
def one : Int := 10000000
def two : Int := 26000000
def mid : Int := 5000000

def I (x : Int) := x=0 ∨ x=4000000 ∨ x=12000000 ∨ x=36000000
def J (y : Int) :=
   (0≤y ∧ y<8000000) ∨ (16000000≤y ∧ y<20000000) ∨
   (24000000≤y ∧ y<44000000) ∨ (48000000≤y ∧ y<72000000)

theorem inner : I 0 := Or.inl rfl
theorem outer : J 0 := by unfold J;omega
theorem pos : 0<B := by unfold B;omega
theorem valid : Digit B 0 := ⟨Int.le_refl _,pos⟩
theorem far_ok : Digit B far := by unfold Digit B far;omega
theorem one_ok : Digit B one := by unfold Digit B one;omega
theorem two_ok : Digit B two := by unfold Digit B two;omega

theorem fill (h : Digit B t) : ∃ x y, I x ∧ J y ∧ x+y=t := by
  have e : J t ∨ J (t-4000000) ∨ J (t-12000000) ∨ J (t-36000000) := by
    unfold J;unfold Digit B at h;omega
  rcases e with k|k|k|k
  · exact ⟨0,t,inner,k,by omega⟩
  · exact ⟨4000000,_,Or.inr (Or.inl rfl),k,by omega⟩
  · exact ⟨12000000,_,Or.inr (Or.inr (Or.inl rfl)),k,by omega⟩
  · exact ⟨36000000,_,Or.inr (Or.inr (Or.inr rfl)),k,by omega⟩

theorem fit (a : I x) (b : J y) : Digit B (x+y) := by
  unfold I at a;unfold J at b;unfold Digit B;omega

def triple : Sides B where
  L := I
  R := J
  lb := by intro x h;unfold I at h;unfold Signed B;omega
  rb := by intro y h;unfold J at h;unfold Signed B;omega
  good := fit
  full := fill

def shifted : Sides B where
  L x := I (x-mid)
  R y := J (y+mid)
  lb := by intro x h;unfold I mid at h;unfold Signed B;omega
  rb := by intro y h;unfold J mid at h;unfold Signed B;omega
  good := by
    intro x y p q
    have h := fit p q
    rwa [show x-mid+(y+mid)=x+y by omega] at h
  full := by
    intro t h
    obtain ⟨x,y,p,q,e⟩ := fill h
    exact ⟨x+mid,y-mid,by simpa,by simpa,by omega⟩

def defaultL := Sides.left valid
def defaultR := Sides.right valid

end GSH.Compare

