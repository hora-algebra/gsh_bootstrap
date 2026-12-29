module

public import GSH.Counter.Request

@[expose] public section

/-!
Every allowed choice of base summands and comparison vectors
extends to the count, provided their tops have the prescribed
sum. This also covers the two exceptional, necessarily plain
cases, with all comparison and top summands zero.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}


namespace Scale
variable (s : Scale)

theorem leftFace (n u x a : Int) (pos : 0≤u) (small : u<101*s.C)
    (lo : -s.J<x) (hi : x<s.J) :
    (s.front n u x a).L s := by
  have c := s.cp
  constructor <;> simp only [front,leftCost] <;>
    first | omega | split <;> omega

theorem ordinaryCost (n v : Int) (lo : -102*s.C<v) (hi : v<s.M+2*s.C)
    (e : s.mode n=.ordinary) :
    Digit (2*s.Q) (s.rightCost n v) ∧
    Digit s.Q (s.rightCost n v-10*v-s.Q/2) := by
  have := s.cp
  have := s.gate.middle
  have := s.gate.high
  obtain ⟨a,b⟩ := s.phase n
  simp only [rightCost,e,↓reduceIte,Digit]
  omega

theorem otherCost (n u : Int) (wide : 20*s.C≤n) (pos : 0≤u)
    (small : u<s.C) (e : s.mode n≠.ordinary) :
    Digit (2*s.Q) (s.rightCost n (s.weight n-u)) := by
  have := s.cp
  have := s.gate.middle
  have := s.gate.high
  obtain ⟨a,b⟩ := s.exceptional n wide e
  obtain ⟨i,j⟩ := s.remainder n
  have := s.stack_pos n wide
  unfold delta at *
  simp only [Digit,rightCost,e,↓reduceIte]
  split
  · have := s.borrow n ‹_›; omega
  · omega

theorem leftOffer (n u x a : Int) (alt : s.mode n≠.ordinary → x=0 ∧ a=0) :
    (s.front n u x a).leftOK (s.mode n) := by
  cases e : s.mode n <;> simp [Face.leftOK,front,leftCost,e] at *
  all_goals exact alt

theorem rightOffer (n v y b : Int) (wide : 20*s.C≤n) (lo : -102*s.C<v) (hi : v<s.M+2*s.C)
    (alt : s.mode n≠.ordinary → y=0 ∧ b=0) :
    (s.back n v y b).rightOK s (s.mode n) := by
  cases e : s.mode n
  · exact (s.ordinaryCost n v lo hi e).2
  · obtain ⟨m,p⟩ := s.exceptional n wide (by rw [e]; decide)
    obtain ⟨l,r⟩ := alt (by rw [e]; decide)
    simp only [back,Face.rightOK,Face.shifted,rightCost,e,reduceCtorEq,↓reduceIte]
    unfold delta at *
    omega
  · obtain ⟨l,r⟩ := alt (by rw [e]; decide)
    simp [back,Face.rightOK,rightCost,e,l,r,s.tiny n e]

theorem obtainMatch (n u x y a b : Int) (wide : 20*s.C≤n)
    (pos : 0≤u) (small : u<101*s.C) (lo : -s.J<x) (hi : x<s.J)
    (lo' : -s.J<y) (hi' : y<s.J) (digits : x+y=s.ask n)
    (alt : s.mode n≠.ordinary → u<s.C ∧ x=0 ∧ y=0 ∧ a=0 ∧ b=0) :
    Face.Match s (s.mode n) (s.front n u x a) (s.back n (s.weight n-u) y b) := by
  obtain ⟨l,r⟩ := s.remainder n
  have c := s.cp
  have low : -102*s.C<s.weight n-u := by omega
  have high : s.weight n-u<s.M+2*s.C := by omega
  have hv : Digit (2*s.Q) (s.rightCost n (s.weight n-u)) := by
    by_cases e : s.mode n=.ordinary
    · exact (s.ordinaryCost n _ low high e).1
    · exact s.otherCost n u wide pos (alt e).1 e
  refine ⟨s.leftFace n u x a pos small lo hi,⟨low,high,hv.1,hv.2,lo',hi'⟩,?_,?_,?_,?_⟩
  · simp only [front,back,Digit]; omega
  · simp only [front,back,digits]; exact s.desired n
  · exact s.leftOffer n u x a (fun e => by obtain ⟨_,m,_,p,_⟩ := alt e; exact ⟨m,p⟩)
  · exact s.rightOffer n _ y b wide low high
      (fun e => by obtain ⟨_,_,m,_,p⟩ := alt e; exact ⟨m,p⟩)

end Scale
end GSH.Counter

