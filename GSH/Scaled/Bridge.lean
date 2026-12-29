module

public import GSH.Scaled.Caps

@[expose] public section

/-!
Attachment of the actual unilateral witnesses. On a right, ask
for existence of *one* legal arithmetic counterpart on that
tag, with no letter constraints. This verifies the range of the
signed physical right summand. It plainly costs nothing on any
offered pair and is a condition on that right alone.
-/
set_option autoImplicit false
namespace GSH.Scaled
open FineSignal Coarse Multiple Stages Physical
variable {L H A E : Type} {m d s f c n k : Nat} {r δ τ : Int}
    {Λ : Fin s → Type} {U : Demand s} {G : Dispatch Λ U δ f c}
    {S : Scale L H m r} {P : Coupling G S d}

structure Bridge (P : Coupling G S d) (A E : Type) (n : Nat) (τ : Int) (k : Nat) where
  B : Reading P (Info n E)
  F : High.Frame n τ k
  total : F.N=P.N
  cert : P.T → Word A
  offset : P.T → Int
  divides : ∀ t j, (B.info t).1=.ordinary j →
    ∀ i, j.h.val≤i → i<n → P.D*P.A.W.top t.1∣(F.lev (i+1)).L

abbrev Tags (P : Coupling G S d) := P.T × Option S.T
def tag {P : Coupling G S d} (x : P.Arm) : Tags P := (x.t,x.e)
theorem tags (P : Coupling G S d) : Listed (Tags P) :=
  (tag_listed G.part).prod S.A.G.A.listed.opt

theorem same {x y : P.Arm} : tag x=tag y ↔ P.Together x y := Prod.mk.injEq .. |>.to_iff

namespace Bridge
variable (C : Bridge P A E n τ k)

def live (x : P.Arm) :=
  P.Lhs x ∧ C.B.valid x.t ∧ Digit P.N (P.physical x) ∧
  (∀ j, (C.B.info x.t).1=.ordinary j → Band C.F j (C.offset x.t) (P.physical x)) ∧
  ((∀ j, (C.B.info x.t).1≠.ordinary j) → (C.F.lev n).M<P.physical x)

def Lhs (t : Tags P) (a : Int) :=
  ∃ x : P.Arm, tag x=t ∧ P.physical x=a ∧ C.live x
def Rhs (t : Tags P) (b : Int) :=
  ∃ y : P.Arm, tag y=t ∧ P.physical y=b ∧ P.Rhs y ∧
    ∃ x, C.live x ∧ P.Together x y

variable {t u : Tags P} {a a' b z : Int}

theorem right (v : C.Rhs t b) : -C.F.N<b ∧ b<C.F.N := by
  obtain ⟨y,_,rfl,h,x,g,e⟩ := v
  have r := (Coupling.legal g.1.1 h.1 e).1
  have s := g.2.2.1
  unfold Digit at r s
  rw [C.total]
  omega

theorem agree (l : C.Lhs t a) (v : C.Rhs t b) :
    0≤a+b ∧ a+b<C.F.N ∧ C.B.read (a+b)=C.B.claim t.1 ∧
    (P.extension t.1=true → a+b=P.D-1) := by
  obtain ⟨x,rfl,rfl,h⟩ := l
  obtain ⟨y,e,rfl,g,_⟩ := v
  obtain ⟨⟨lo,hi⟩,ans,ext⟩ := C.B.agree h.1 g (same.mp e.symm)
  rw [C.total]
  exact ⟨lo,hi,ans,ext⟩

theorem stable {j : High.Family n} (l : C.Lhs t a) (l' : C.Lhs t a')
    (v : C.Rhs t b) (h : (C.B.info t.1).1=.ordinary j) :
    High.EqualCaps C.F j.h.val (a+b) (a'+b) a a' := by
  obtain ⟨x,rfl,rfl,hx⟩ := l
  obtain ⟨w,e,rfl,hw⟩ := l'
  obtain ⟨y,v,rfl,g,_⟩ := v
  intro i lo hi
  have pos := (C.F.general (show i+1≤n by omega)).upper
  have lpos : 0<(C.F.lev (i+1)).L := by
    rcases C.F.strong hi with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
    omega
  have eq := fixed_cap hx.1.1 hw.1.1 g.1 (same.mp v.symm)
    (same.mp (e.trans v.symm)) lpos (C.divides x.t j h i lo hi)
  unfold High.cap
  omega

theorem cross (ne : t≠u) (l : C.Lhs t a) (v : C.Rhs u b)
    (z0 : Near C.F.N P.D a b z) :
    C.B.read z=some (C.B.info t.1,C.B.info u.1) := by
  obtain ⟨x,rfl,rfl,hx⟩ := l
  obtain ⟨y,rfl,rfl,g,_⟩ := v
  rw [C.total] at z0
  exact C.B.cross hx.1 g hx.2.1 (fun h => ne (same.mpr h)) z0

noncomputable def frame : Frame A E n τ k where
  toFrame := C.F
  D := P.D
  positive := P.dp
  divides := by rw [C.total];exact Int.dvd_mul_right ..
  Tag := Tags P
  tags := tags P
  info := fun t => C.B.info t.1
  cert := fun t => C.cert t.1
  offset := fun t => C.offset t.1
  tail := fun t => P.extension t.1
  L := C.Lhs
  R := C.Rhs
  read := C.B.read
  claim := fun t => C.B.claim t.1
  left := by
    rintro t a ⟨x,rfl,rfl,h⟩
    rw [C.total]
    exact ⟨h.2.2.1.1,h.2.2.1.2,h.2.2.2.1⟩
  beyond := by
    rintro t a ⟨x,rfl,rfl,h⟩
    exact h.2.2.2.2
  right := C.right
  agree := C.agree
  stable := C.stable
  cross := C.cross

end Bridge
end GSH.Scaled

