module

public import GSH.Pulse.Stability

@[expose] public section

/-!
A single early finite alphabet for the agreement data of all distant
trials. The inner family communicates a congruence in place of a list
of large caps. Every equality quantified by the left test can be
verified without letters following the physical cut.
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

open GSH.Stages (listed_pi listed_inj)

/-- The final symbol stops at the cut. Multiplication by the suffix
to an actual payment or comparison is done after the cut. -/
structure Seal (M : Type) (n : Nat) where
  data : High.Vector M n
  both : Flags n
  front : Letters M

theorem listSeal (hm : Listed M) (n : Nat) : Listed (Seal M n) := by
  have vec : Listed (High.Vector M n) := listed_pi (Listed.fin _) (fun _ => hm.prod listBool)
  have yes : Listed (Flags n) := listed_pi (Listed.fin _) (fun _ => listProp)
  apply listed_inj (vec.prod (yes.prod (hm.prod listBool))) (fun p => (p.data,p.both,p.front))
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩
  simp

def snap (T : Action A M V) (F : High.Frame n τ k) (f : Line A) (t : Int)
    (w : Path) (x : Int) : Seal M n :=
  ⟨tape (block T f) w n,flags F t w,last (block T f) x w n⟩

theorem fixed (T : Action A M V) (p : Track Z f t w) (a : Track Z h t b)
    (size : (F.lev n).M≤x) (same : Same 0 x f h) :
    snap T F f t w x=snap T F h t b x := by
  obtain ⟨c,d⟩ := visible_data T p a size same
  have e : flags F t w=flags F t b := by
    funext i
    have eq := prefix_eq p a (Nat.le_refl n)
      (fun _ l u => same _ l (by omega)) (.inl rfl)
      (i:=i.val+1) i.isLt
    simp only [flags,eq]
  rw [snap,snap,c,d,e]

def test (T : Action A M V) (Z : Markers A F) (s : Seal M n)
    (scalar modulus x : Int) (p : Word A) :=
  ∀ h u b, cut h 0 x=p → Track Z h u b → scalar%modulus=u%modulus →
    s=snap T F h u b x

theorem test_large (T : Action A M V) (p : Track Z f t w)
    (size : (F.lev n).M≤x) :
    test T Z (snap T F f t w x) t (F.lev n).L x (cut f 0 x) := by
  intro h u b eq run same
  have step (i) (hi : i<n) : t%(F.lev (i+1)).L=u%(F.lev (i+1)).L :=
    Mix.Residues.down same (F.chain hi (Nat.le_refl _))
  have run' : Track Z h t b := by
    refine ⟨run.init,run.bounds,?_⟩
    intro i hi
    simpa only [cap,step i hi] using run.step i hi
  have e : flags F t b=flags F u b := by
    funext i
    simp only [flags,step i.val i.isLt]
  apply Eq.trans (fixed T p run' size (same_of_cut eq.symm))
  rw [snap,snap,e]

namespace Interior
variable {F : High.Frame n (product m) k} {Z : Markers A F}
    (h₀ : Interior F w j q l r) (p : Track Z f t w)
    (per : Periodic q g) (word : Same l r f g)
    (a₀ : Track Z f u b) (phase : t%(q*product m)=u%(q*product m))
    (T : Action A M V) (small : GSH.Mix.Small (fun _ : M => True) m)

include h₀ p per word a₀ phase small in
theorem vector :
    tape (block T f) w n=tape (block T f) b n := by
  funext i
  by_cases lo : i.val<j
  · exact same_data p a₀ h₀.count (fun _ _ _ => rfl) (.inr h₀.early) lo
  have pos : j≤i.val := by omega
  have h := i.isLt
  have le := Nat.le_of_lt h
  have d := moved T small h₀.pos per word
    (h₀.rep p per word a₀ phase le)
    (h₀.rep p per word a₀ phase (i:=i.val+1) h)
    (h₀.width p p pos h) (h₀.width a₀ p pos h) (h₀.width a₀ a₀ pos h)
  simp only [tape,edge,d,h₀.bit p per word a₀ le,
    h₀.bit p per word a₀ (i:=i.val+1) h]

include h₀ p per word a₀ phase small in
theorem sample (mx : (F.lev n).M+product m*q≤x) (my : (F.lev n).M+product m*q≤y)
    (phase' : Movable q (product m) l r x y) :
    snap T F f t w x=snap T F f u b y := by
  have le := Nat.le_refl n
  have := p.bounds _ le
  have := a₀.bounds _ le
  have d := moved T small h₀.pos per word
    (h₀.rep p per word a₀ phase le) phase' (by omega) (by omega) (by omega)
  simp only [snap,h₀.vector p per word a₀ phase T small,
    h₀.status p per word a₀,last,d,h₀.bit p per word a₀ le]

include h₀ p per word small in
theorem test_inner (mx : (F.lev n).M+product m*q≤x) (my : (F.lev n).M+product m*q≤y)
    (phase' : Movable q (product m) l r x y) :
    test T Z (snap T F f t w x) t (q*product m) y (cut f 0 y) := by
  intro h u b eq run phase
  have size : (F.lev n).M≤y := by have := Int.mul_pos (prod_pos m) h₀.pos;omega
  have s := spec Z f u
  exact (h₀.sample p per word s phase T small mx my phase').trans
    (fixed T s run size (same_of_cut eq.symm))

end Interior
end
end GSH.Pulse
