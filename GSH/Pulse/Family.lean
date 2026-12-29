module

public import GSH.Pulse.Extra

@[expose] public section

/-!
All data for an extra sweep can be chosen before its individual
witnesses. The set A of pairs consists of the nominal displacement
and the displacement including any additional whole turns.
-/
set_option autoImplicit false
namespace GSH.Pulse
open GSH.High GSH.Scan GSH.Avoider GSH.Mix.Period
open scoped Classical
open GSH.Mix.Phases (product prod_pos)
noncomputable section
variable {A M V C E H D : Type} {n k i j a m : Nat} {τ t x y o u r : Int}
  {F : High.Frame n τ k} {Z : Markers A F} {f h : Line A} {w b : Path}
  {T : Action A M V} {v : High.Vector M n} {z : Flags n}

variable {q l x' y' : Int} {g : Line A}


def FamilyRows (F : High.Frame n τ k) (f : Line A) (t : Int)
    (U : Int → Int → Prop) (v : Line A) (y : Int) :=
  ∃ a x, U a x ∧ Same 0 (30*F.N) (shift f x) v ∧ y=t-a

structure Sweep (F : High.Frame n τ k) (f g : Line A) (q l r x : Int)
    (U : Int → Int → Prop) : Prop where
  pos : 0<q
  per : Periodic q g
  word : Same l r f g
  start : (F.lev n).M+τ*q≤x
  warm : Warm q τ l r x
  whole : ∀ a b, U a b → (F.lev n).M+τ*q≤b ∧ Warm q τ l r b ∧
    x%(q*τ)=b%(q*τ) ∧ b+30*F.N≤r
  guards :
    (∃ o, ∀ a b, U a b → a%(F.lev n).L=o%(F.lev n).L) ∨
    (∃ c, ∀ a b, U a b → ∃ o, 0≤o ∧ o<F.a ∧ q∣o-c ∧ a%(F.lev n).L=o%(F.lev n).L)

namespace Sweep
variable {U : Int → Int → Prop} (s : Sweep F f g q l r x U)

include s in
theorem observations (t : Int) :
    ∃ h u, WideRows.Extra F (FamilyRows F f t U) h u := by
  have text (v y) (e : FamilyRows F f t U v y) :
      Same 0 (30*F.N) v (shift g x) ∧ ∃ a b, U a b ∧ y=t-a := by
    obtain ⟨a,b,p,join,eq⟩ := e
    obtain ⟨_,w,ph,room⟩ := s.whole a b p
    refine ⟨?_,a,b,p,eq⟩
    have pos := Int.mul_pos F.tp s.pos
    intro i lo hi
    rw [←join i lo hi]
    unfold shift
    rw [s.word _ (by have := w.1;omega) (by omega)]
    exact s.per.value (Mix.Residues.congr_add
      (Mix.Residues.down ph.symm (Int.dvd_mul_right _ _)) rfl)
  rcases s.guards with ⟨o,guard⟩|⟨c,guard⟩
  · refine ⟨shift g x,t-o,WideRows.single ?_⟩
    intro v y e
    obtain ⟨a,b,d,p,eq⟩ := text _ _ e
    exact ⟨a,by rw [eq,Int.sub_emod,Int.sub_emod t o,guard b d p]⟩
  · refine ⟨_,t,WideRows.periodic (q:=q) (C:=c) (f:=shift g x) ?_ ?_⟩
    · intro i
      unfold shift
      rw [←Int.add_assoc]
      exact s.per _
    intro v y e
    obtain ⟨a,b,d,p,eq⟩ := text _ _ e
    obtain ⟨o,lo,hi,div,al⟩ := guard b d p
    exact ⟨a,o,lo,hi,div,by rw [eq,Int.sub_emod,Int.sub_emod t o,al]⟩

end Sweep

/-- The only small-period assumption is in the first alternative.
The other alternative asks for one exact residue modulo the order
through all ordinary trials. -/
def ValidMode (F : High.Frame n τ k) (w : Path) (q l r u : Int) :=
  (∃ j, Interior F w j q l r ∧ u=q*τ) ∨ u=(F.lev n).L

structure ExtraChoice (T : Action A M V) (Z : Markers A F) (D : Type) (d : Int)
    (f : Line A) (t u : Int) (U : Int → Int → Prop) (a : Nat) where
  data : Data M D n a
  details : Seal M n
  sender : ∀ x y, U x y → extraLeft T Z data details t u y (cut f 0 y)
  receiver : ∀ x y, U x y → ∀ h, Same 0 (30*F.N) (shift f y) h →
    fullRows T Z d data.rows h (t-x)

variable {U : Int → Int → Prop}

theorem supply_extra {F : High.Frame n (product m) k} {Z : Markers A F}
    (T : Action A M V) (small : GSH.Mix.Small (fun _ : M => True) m)
    (p : Track Z f t w) (s : Sweep F f g q l r x U)
    (mode : ValidMode F w q l r u) (seed : D) (d : Int)
    (ll : List (Letters M)) (all : ∀ a, a∈ll) :
    Nonempty (ExtraChoice T Z D d f t u U ll.length) := by
  obtain ⟨h,c,good⟩ := s.observations t
  obtain ⟨L,ok⟩ := extras_rows T Z d ll all good
  obtain ⟨query,haveQ⟩ := query_supply T p
  let a : Data M D n ll.length := ⟨tape (block T f) w n,false,L,seed,query⟩
  refine ⟨⟨a,snap T F f t w x,?_,?_⟩⟩
  · intro x' y e
    obtain ⟨start,warm,phase,_⟩ := s.whole _ _ e
    have pos := Int.mul_pos (prod_pos m) s.pos
    refine ⟨haveQ y (by omega),by omega,?_⟩
    rcases mode with ⟨j,inside,rfl⟩|rfl
    · exact inside.test_inner p s.per s.word T small s.start start (slide s.warm warm phase)
    exact outer T small p s.pos s.per s.word s.start start (slide s.warm warm phase)
  · intro x y e v same
    exact ok v _ ⟨x,y,e,same,rfl⟩

end
end GSH.Pulse
