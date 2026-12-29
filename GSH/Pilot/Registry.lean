module

public import GSH.Pilot.Moduli

@[expose] public section

/-!
Packing one sum address and a private register for every
index, including all copies, into the independent multiplier
of the physical shift. The source sets can be any listed types.
-/
set_option autoImplicit false
namespace GSH.Pilot
open Mix Mix.Residues
variable {I : Type} {U N S B q l α t y p : Int}

structure Registry (I : Type) (U N : Int) where
  book : Addresses.Book I
  list : List I
  all : ∀ i, i∈list
  m : I → Int
  pp : 0<book.order
  sep : Coprime U book.order
  large : ∀ i, N<m i
  pos : ∀ i, 0<m i
  fresh : ∀ i, Coprime (U*book.order) (m i)
  apart : list.Pairwise (fun i j => Coprime (m i) (m j))

theorem registry (h : Listed I) (p : 0<U) (N : Int) : Nonempty (Registry I U N) := by
  obtain ⟨book,_,hp,sep⟩ := addresses h p (Int.le_refl 0)
  obtain ⟨l,nd,ok⟩ := distinct h
  obtain ⟨m,s,w⟩ := privateOrders (Int.mul_pos p hp) N l nd
  exact ⟨⟨book,l,ok,m,hp,sep,fun i => (s i (ok i)).1,fun i => (s i (ok i)).2.1,
    fun i => (s i (ok i)).2.2,w⟩⟩

namespace Registry
variable (R : Registry I U N)

def width : Int := R.book.order*mulAll R.m R.list
theorem positive : 0<R.width :=
  Int.mul_pos R.pp (mulAll.positive (fun i _ => R.pos i))

theorem coprime : Coprime U R.width :=
  R.sep.product (Coprime.all (fun i _ =>
    ((R.fresh i).symm.part (Int.dvd_mul_right ..)).symm))

theorem pin (x : I) (nom : Digit N y) :
    ∃ r, ∀ z, z%R.width=r%R.width → Guards.Lift R.book R.m z x y := by
  classical
  let rule := fun j => if j=x then y else 0
  obtain ⟨w,q⟩ := simultaneous R.apart rule
  have split : Coprime R.book.order (mulAll R.m R.list) :=
    Coprime.all (fun i _ => ((R.fresh i).symm.part (Int.dvd_mul_left ..)).symm)
  obtain ⟨r,e,u⟩ := split.crt (R.book.addr x) w
  refine ⟨r,?_⟩
  intro z h
  have read (i : I) : z%(R.m i)=rule i%(R.m i) :=
    (down ((down h (Int.dvd_mul_left ..)).trans u)
      (mulAll.factor (R.all i))).trans (q _ (R.all i))
  refine ⟨⟨Carry.Close.of_eq_mod ((down h (Int.dvd_mul_right ..)).trans e),?_⟩,?_⟩
  · rw [read]
    simp only [rule,ite_true]
    exact Int.emod_eq_of_lt nom.1 (Int.lt_trans nom.2 (R.large _))
  intro j ne
  rw [read]
  simp [rule,ne]

theorem reserve (aq : q∣U) (ps : 0<S) (pb : 0<B) (cop : Coprime S U)
    (demand : S*R.width*(U/q)∣B)
    (phase : t%q=(l+α)%q) (p : Int) (x : I) (nom : Digit N y) :
    ∃ x₀, Digit B x₀ ∧ ∀ X, X%B=x₀ → p+y<l+q*X+α →
      ∃ e, 0<e ∧ p+y+e*S=l+q*X+α ∧ (p+y+e*S)%U=t%U ∧
        Guards.Lift R.book R.m e x y := by
  obtain ⟨r,h⟩ := R.pin x nom
  obtain ⟨x₀,lo,hi,e⟩ := LongLift.reserve aq ps pb cop R.coprime demand phase (p+y) r
  refine ⟨x₀,⟨lo,hi⟩,?_⟩
  intro X q d
  obtain ⟨e,u,v,s,m⟩ := e X q d
  exact ⟨e,u,v,s,h _ m⟩

end Registry
end GSH.Pilot
