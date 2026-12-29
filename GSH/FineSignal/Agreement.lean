module

public import GSH.FineSignal.Coupling

@[expose] public section

set_option autoImplicit false
namespace GSH.FineSignal.Coupling
open Coarse Stages Multiple Ordinary
variable {L H : Type} {r δ : Int} {m d s k c : Nat}
variable {E : Fin s → Type} {U : Demand s}
variable {G : Dispatch E U δ k c} {S : Scale L H m r}
variable {P : Coupling G S d} {x y x' y' : P.Arm} {z v : Int}

theorem Together.swap (eq : P.Together x y) : P.Together y x := ⟨eq.1.symm,eq.2.symm⟩
theorem Together.next (eq : P.Together x y) (eq' : P.Together y y') : P.Together x y' :=
  ⟨eq.1.trans eq'.1,eq.2.trans eq'.2⟩

theorem angular (h : P.left x) (g : P.right y) (eq : x.t=y.t) :
    Digit P.A.W.N (x.a+y.a) ∧ (x.a+y.a)%P.A.Q=x.g+y.g ∧
    P.A.read (x.a+y.a)=G.claim x.t ∧ P.A.lists (x.a+y.a)=G.proposed x.t ∧
    omits (G.claim x.t) (P.A.label x.t) :=
  Place.accord h.1 (eq.symm ▸ g.1)

theorem fine (h : P.left x) (g : P.right y) (eq : P.Together x y) :
    Digit P.D (x.α+y.α) ∧
    ∀ k, S.signal (x.α+y.α) k ↔ S.proposed (S.view (P.target x.t)) k := by
  have hg := g.2.1
  rw [←eq.1,←eq.2] at hg
  exact Scale.ordinary h.2.1 hg

theorem total (x y : P.Arm) :
    P.physical x+P.physical y=x.α+y.α+P.D*(x.a+y.a) := by
  unfold physical
  grind

theorem legal (h : P.left x) (g : P.right y) (eq : P.Together x y) :
    Digit P.N (P.physical x+P.physical y) ∧
    (P.physical x+P.physical y)/P.D=x.a+y.a ∧
    (P.physical x+P.physical y)%P.D=x.α+y.α := by
  have lower := (fine h g eq).1
  have upper := (angular h g eq.1).1
  rw [total]
  exact ⟨combine P.dp lower upper,(Int.ediv_emod_unique P.dp).mpr ⟨rfl,lower⟩⟩

theorem certify (h : P.left x) (g : P.right y) (eq : P.Together x y)
    (valid : P.extension x.t=true → P.extreme x y) :
    P.Lhs x ∧ P.Rhs y :=
  ⟨⟨h,fun e => ⟨y,g,eq,valid e⟩⟩, g,fun e => ⟨x,h,eq,valid (eq.1.symm ▸ e)⟩⟩

theorem endpoint (h : P.Lhs x) (g : P.Rhs y) (eq : P.Together x y)
    (ext : P.extension x.t=true) : P.extreme x y := by
  obtain ⟨y',f,p,a,b⟩ := h.2 ext
  obtain ⟨x',w,q,i,j⟩ := g.2 (eq.1 ▸ ext)
  have other := q.next (eq.swap.next p)
  have d := (angular h.1 g.1 eq.1).1.1
  have da := (angular w f other.1).1.1
  have e := (fine h.1 g.1 eq).1.2
  have ea := (fine w f other).1.2
  unfold extreme
  omega

theorem decided (h : P.left x) (g : P.right y) (eq : P.Together x y) (l : L) :
    P.picked (x.a+y.a) (x.α+y.α) l ↔
    S.proposed (S.view (P.target x.t)) l ∧
      ¬S.blocked P.project (G.proposed x.t false) l := by
  rw [picked,(fine h g eq).2,(angular h g eq.1).2.2.2.1]

end GSH.FineSignal.Coupling
