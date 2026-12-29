module

public import GSH.Mixed.Ballots
public import GSH.Mixed.Aligned

@[expose] public section

/-!
The source disclosure and the receipt disclosure are separate.
The former requires only that an opening with this ticket and
counting site on one side is available on the other side. The
latter concerns acceptance of installations and retention of
the accessible cache. The geometric travel is derived here.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Pay (Goal Limits Offer)
variable {P Q : Line} {i j k a q r m δ : Nat} {t : Tape α M D d}

open GSH.Mixed.PacketSpec
variable {p : Param} {T : Action α M V}

open Journal Almanac
variable {R : Raw α g} {C : Code α M}
    {F : Almanac T R s C L D}
    {x y z u : Tape α M D g.d} {w : Journal α M D g.d}
    {o : Ticket p M V}

variable {S : Shots (Symbol α M D g.d) p M V}
    {d₀ d₁ : Bid p M V}


abbrev Crossing (F : Almanac T R s C L D) (w : Journal α M D g.d)
    (x y z : Tape α M D g.d) :=
  CommonSite F (headAt w) (attach w (x++y)) (attach w (x++z)) (headAt w+headAt x)

def Due (F : Almanac T R s C L D) (w : Journal α M D g.d)
    (u : Tape α M D g.d) (m i j : Nat) :=
  i=0 ∨ block (F.changed (attach w u)) (point w u (i-1))+m ≤
    block (F.changed (attach w u)) (point w u j)

def Shots.Causal (S : Shots (Symbol α M D g.d) p M V)
    (F : Almanac T R s C L D) (w : Journal α M D g.d) (m : Nat) :=
  ∀ ⦃x y z i a o⦄, Crossing F w x y z → Canonical x →
    Due F w (x++y) m i x.length → S.draw (x++y) i a=some o →
    F.Normal w (x++y) a x.length o → S.draw (x++z) i a=some o

def Author.Fixed {K Y : Type} (A : Author (Symbol α M D g.d) p M V K Y)
    (F : Almanac T R s C L D) (w : Journal α M D g.d) :=
  ∀ ⦃x y z d⦄, Crossing F w x y z → Canonical x →
    A.decide (x++y) x.length d=A.decide (x++z) x.length d

theorem Due.both (h : Crossing F w x y z) (le : i-1≤x.length)
    (k : Due F w (x++y) m i x.length) :
    Due F w (x++z) m i x.length := by
  have l := point_order w (x++y) le
  rw [cut] at l
  unfold Due at k ⊢
  rw [cut,h.same_block l,h.same_block (Nat.le_refl _),point_common w le y z] at k
  rwa [cut]

theorem Almanac.Travel.transfer (h : F.Travel w (x++y) a x.length o)
    (e : Crossing F w x y z) (proper : F.Normal w (x++y) a x.length o) :
    F.Travel w (x++z) a x.length o := by
  have l := h.within.1
  have k := point_order w (x++y) l
  rw [cut] at k
  obtain ⟨t,b,m⟩ := proper
  rw [cut] at m
  have s := m.transfer e.now e.here.2 (Nat.le_refl _)
  have g := (e.same_visit k).mp b
  rw [point_common w l y z] at g s
  exact ⟨e.second,h.2.1,(FirstGap.crossing l y z).mp h.2.2.1,
    Or.inl ⟨(FirstGap.crossing (Nat.le_refl _) y z).mp t,g,by rw [cut];exact s⟩⟩

namespace Shots.Submitted
variable (h : S.Submitted F w (x++y) i x.length d₀)
    (u₀ : d₀.plan.mode≠Pay.Mode.terminalV)
include h u₀

theorem placed : Canonical x ∧
    Alive (F.changed (attach w (x++y))) (headAt w+headAt x) := by
  obtain ⟨_,_,_,k,rfl⟩ := h
  have m := k.ord u₀
  rw [←cut w x y]
  exact ⟨(FirstGap.split x y).mp m.1,m.2.2.site⟩

theorem counted (l : d₀.plan.aim.general=false) :
    Attend (F.changed (attach w (x++y))) (headAt w+headAt x) := by
  obtain ⟨_,_,_,k,rfl⟩ := h
  have m := k.ord u₀
  rw [←cut w x y]
  exact m.2.2.ordinary m.2.1 l

theorem transfer (shown : S.Causal F w m) (e : Crossing F w x y z)
    (k : Due F w (x++y) m i x.length) :
    S.Submitted F w (x++z) i x.length d₀ := by
  obtain ⟨a,o,v,j,rfl⟩ := h
  have w₀ := j.ord u₀
  refine ⟨a,o,shown e ((FirstGap.split _ _).mp w₀.1) k v w₀,j.transfer e w₀,?_⟩
  simp only [payoff,Ordered,List.take_left]

end Shots.Submitted

end
end GSH.Mixed.Cold
