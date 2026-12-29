module

public import GSH.Counter.Roles

@[expose] public section

/-!
Neutral and unshifted arms. The unshifted right uses the
ordinary Euclidean coordinates of y−10C, even for small y.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}


namespace Face
variable {f g : Face}

def short (s : Scale) (x : Int) : Face := ⟨x-10*s.C,0,0,0⟩
def shortLeft (s : Scale) (f : Face) :=
  f=short s (f.age s) ∧ -1≤f.age s ∧ f.age s≤s.C
def shortRight (s : Scale) (g : Face) :=
  g=short s (g.age s) ∧ 0≤g.age s ∧ g.age s≤50*s.C

def P (s : Scale) (y : Int) : Face :=
  let r := y-10*s.C
  ⟨r%s.M,(r/s.M)%s.Q,(r/s.step)%s.J,(r/s.step)/s.J⟩

theorem short_age (s : Scale) (x : Int) : (short s x).age s=x := by
  simp [age,short,pos];omega

theorem short_left (h : -1≤x) (e : x≤s.C) :
    (short s x).shortLeft s := by
  unfold shortLeft;rw [short_age];exact ⟨rfl,h,e⟩

theorem short_right (h : 0≤y) (e : y≤50*s.C) :
    (short s y).shortRight s := by
  unfold shortRight;rw [short_age];exact ⟨rfl,h,e⟩

theorem small_right (h : f.shortLeft s) (e : n<30*s.C) (k : 0≤n-f.age s) :
    (short s (n-f.age s)).shortRight s := by
  have := h.2
  have := s.cp
  exact short_right k (by omega)

theorem shortLeft.bound (h : f.shortLeft s) : f.L s ∧ f.top=0 := by
  obtain ⟨e,l,k⟩ := h
  have := s.jp
  have := s.cp
  rw [e]
  exact ⟨⟨by simp [short]; omega, by simp [short];omega,Int.le_refl _,
    by simp [short];omega,by simp [short]; omega,s.compPos⟩,rfl⟩

theorem shortRight.bound (h : g.shortRight s) : g.R s ∧ g.top=0 := by
  obtain ⟨e,l,k⟩ := h
  have := s.jp
  have := s.cp
  have := s.gate.high
  have := s.gate.middle
  rw [e]
  exact ⟨⟨by simp [short]; omega,by simp [short];omega,Int.le_refl _,
    by simp [short];omega,by simp [short];omega,s.compPos⟩,rfl⟩

theorem pPos (s : Scale) (y : Int) : (P s y).pos s=(y-10*s.C)/s.step :=
  Int.emod_add_mul_ediv ..

theorem pTop (s : Scale) (y : Int) : (P s y).top=(y-10*s.C)/s.base := by
  simp only [P,Scale.base,Mix.Gates.nested_floor s.stepPos s.compPos]

theorem pAge (s : Scale) (y : Int) : (P s y).age s=y := by
  rw [age,pPos]
  have e : ((y-10*s.C)/s.M)%s.Q+s.Q*((y-10*s.C)/s.step)=(y-10*s.C)/s.M := by
    rw [Scale.step,←Mix.Gates.nested_floor s.mp s.qp,Int.emod_add_mul_ediv]
  rw [← show s.M*s.Q=s.step from rfl,Int.mul_assoc,
    Int.add_assoc (10*s.C+(P s y).u),←Int.mul_add]
  unfold Scale.step at e
  simp only [P,e,Int.add_assoc,Int.emod_add_mul_ediv]
  omega

theorem pBound (s : Scale) (y : Int) : (P s y).R s := by
  obtain ⟨a,b⟩ := Ordinary.rem s.mp (y-10*s.C)
  obtain ⟨c,d⟩ := Ordinary.rem s.qp ((y-10*s.C)/s.M)
  obtain ⟨e,f⟩ := Ordinary.rem s.compPos ((y-10*s.C)/s.step)
  have := s.cp
  have := s.qp
  have := s.jp
  constructor <;> simp only [P] <;> omega

theorem pRange (l : 0≤y) (h : y≤1500*s.base) :
    -1≤(P s y).top ∧ (P s y).top≤1500 := by
  rw [pTop]
  have := s.gate.middle
  have := s.cp
  have mbase : s.M≤s.base := Int.le_of_dvd s.basePos (Int.dvd_trans s.center s.units)
  constructor
  · rw [Int.le_ediv_iff_mul_le s.basePos];omega
  · rw [Int.ediv_le_iff_le_mul s.basePos];omega

end Face
end GSH.Counter

