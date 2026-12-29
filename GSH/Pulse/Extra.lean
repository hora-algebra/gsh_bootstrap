module

public import GSH.Pulse.Seal
public import GSH.Pinning.Interface

@[expose] public section

/-!
A whole phase class of intended extra positions uses the same seal.
The second congruence below is checked with the nominal displacement.
The product and the letter tests always use the actual displacement.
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


def Warm (q τ l r x : Int) := l≤x-τ*q ∧ x+τ*q≤r

theorem slide (a : Warm q τ l r x) (b : Warm q τ l r y)
    (e : x%(q*τ)=y%(q*τ)) : Movable q τ l r x y :=
  .inr ⟨e,a.1,b.1,a.2,b.2⟩

theorem outer {F : High.Frame n (product m) k} {Z : Markers A F}
    (T : Action A M V) (small : GSH.Mix.Small (fun _ : M => True) m)
    (p : Track Z f t w) (pq : 0<q) (per : Periodic q g) (word : Same l r f g)
    (mx : (F.lev n).M+product m*q≤x) (my : (F.lev n).M+product m*q≤y)
    (ph : Movable q (product m) l r x y) :
    test T Z (snap T F f t w x) t (F.lev n).L y (cut f 0 y) := by
  have nn := Int.mul_pos (prod_pos m) pq
  have := p.bounds n (Nat.le_refl n)
  have d := moved T small pq per word (x:=(w n).rep) (.inl rfl)
    ph (by omega) (by omega) (by omega)
  have e : snap T F f t w x=snap T F f t w y := by simp only [snap,last,d]
  rw [e]
  exact test_large T p (by omega)

namespace Seal

def result (T : Action A M V) (B : Table T C n) (R : Rule C V H M n)
    (s : Seal M n) (g : M) : Result C V H M n :=
  ⟨issue B R s.data s.both,(T.mul s.front.1 g,s.front.2)⟩

theorem resume {s : Seal M n} (B : Table T C n) (R : Rule C V H M n)
    (p : Track Z f t w) (size : (F.lev n).M≤x)
    (high : x≤y) (e : s=snap T F f t w x) :
    s.result T B R (block T f x y)=evalAt B R F f t w y := by
  have := p.bounds n (Nat.le_refl n)
  rw [e]
  simp only [result,snap,evalAt,actual,last,block]
  rw [cut_add (l:=(w n).rep) (i:=x) (r:=y) (by omega) high,T.append]

end Seal

def compatiblePhase (J : Physical.Frame A E n τ k) (j : J.Tag) (y t u : Int) :=
  ∀ x, J.L j x → t%u=(x+y)%u

def extraLeft (T : Action A M V) (Z : Markers A F)
    (a : Data M D n i) (s : Seal M n) (t u x : Int) (p : Word A) :=
  sees T Z a.query p ∧ (F.lev n).M≤x ∧ test T Z s t u x p

theorem extra_exact (B : Table T C n) (R : Rule C V H M n)
    {a : Data M D n i} {s : Seal M n}
    {J : Physical.Frame A E n τ k} {j : J.Tag} {Z : Markers A J.toFrame}
    (eq : x+y=t) (ar : J.L j x)
    (ml : extraLeft T Z a s o u x' (cut f 0 x'))
    (mr : compatiblePhase J j y o u)
    (p : Track Z f t w) (high : x'≤r) :
    s.result T B R (block T f x' r)=evalAt B R J.toFrame f t w r :=
  s.resume B R p ml.2.1 high (ml.2.2 f t w rfl p (eq ▸ mr x ar))

theorem exact_scalar {J : Physical.Frame A E n τ k} {j : J.Tag} {Q : Int}
    (caps : Physical.ExtraCaps J Q) (ar : J.L j x)
    (eq : x+y=t)
    (kind : (J.info j).1=.outer ∨ (J.info j).1=.positive) :
    compatiblePhase J j y t (J.lev n).L := by
  intro x' a
  rw [←eq]
  exact caps.cap ar a kind y

theorem inner_scalar {J : Physical.Frame A E n τ k} {j : J.Tag} {Q : Int}
    (caps : Physical.ExtraCaps J Q) (ar : J.L j x)
    (eq : x+y=t)
    (kind : (J.info j).1=.inner) (pq : 0<q) (sm : q≤Q) :
    compatiblePhase J j y t (q*τ) := by
  intro x' a
  rw [←eq]
  exact caps.phase ar a kind pq sm y

open GSH.WideRows (Pool synthetic)
variable {d : Int}

theorem extras_rows (T : Action A M V) (Z : Markers A F) (d : Int)
    (ll : List (Letters M)) (all : ∀ x, x∈ll) {S : Line A → Int → Prop}
    (ready : WideRows.Extra F S f t) :
    ∃ L : Rows M n ll.length, ∀ h y, S h y → fullRows T Z d L h y := by
  refine ⟨⟨Pool T Z d S,fun _ => synthetic ll all ready⟩,?_⟩
  exact fun h y e s r a => ⟨h,y,e,a⟩

end
end GSH.Pulse
