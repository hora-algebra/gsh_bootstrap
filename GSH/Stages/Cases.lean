module

public import GSH.Stages.Reader

@[expose] public section

/-!
The four cases at a stage. An active witness is recovered directly from
the two actual tags. Vetoes on passive rights run over the fixed external
id space and are checked without information from a future left.
-/

set_option autoImplicit false
namespace GSH.Stages.Reader
open Pack Mix.Filters
variable {s k : Nat} {δ : Int} {C D : Type} {d : Domain s δ}
    {b : Reader C D k d} {u v : b.T} {x y z : b.V}
    {l l₀ : d.Point} {r t : d.Id}

theorem active (n : u ≠ v) (h : b.L u x) (g : b.R v y)
    (off : d.book.near δ (d.box.coord l) (d.box.coord (b.loc v)))
    (err : ∀ i, GSH.Close (rad δ) δ (x i+y i) (z i)) :
    b.screen l z (some (b.G.lab u,b.G.lab v)) = some (b.G.lab u,b.G.lab v) := by
  have ok : b.accepts l z (b.G.lab v) := ⟨v,u,rfl,
    b.chart.make.force_active n off (fun i => ⟨x i,y i,h i,g i,to_carry (err i)⟩)⟩
  simp only [screen,ite_eq_left ok]

theorem only_right (g : b.R v y)
    (off : d.book.near δ (d.box.coord l)
      (fun i => d.box.coord (b.loc v) i+d.book.shift δ (some r) i))
    (err : ∀ i, GSH.Close (rad δ) δ (y i) (z i)) (p : Answer C) :
    b.screen l z p=none := by
  apply screen_none
  intro w u
  exact b.chart.make.force_no_active (radix_ok d.pos) off g (fun i => to_carry (err i))

def displaced (d : Domain s δ) (l₀ l : d.Point) (r : d.Id) (t : Option d.Id) :=
  d.book.near δ (d.box.coord l)
    (fun i => d.box.coord l₀ i + d.book.shift δ t i - d.book.shift δ (some r) i)

theorem only_left (h : b.L u x)
    (g : ¬b.veto r l₀ y) (off : displaced d l₀ l r none)
    (err : ∀ i, GSH.Close (rad δ) δ (x i+y i) (z i)) (p : Answer C) :
    b.screen l z p=none := by
  apply screen_none
  intro w v
  exact b.chart.make.force_no_passive (k:=some u) g (by simp) off (.inl rfl)
    (fun i => ⟨x i,h i,to_carry (err i)⟩)

theorem neither (n : r ≠ t) (g : ¬b.veto r l₀ y)
    (off : displaced d l₀ l r (some t))
    (err : ∀ i, GSH.Close (rad δ) δ (y i) (z i)) (p : Answer C) :
    b.screen l z p=none := by
  apply screen_none
  intro w v
  exact b.chart.make.force_no_passive (k:=none) g (fun eq => n (Option.some.inj eq))
    off (.inr rfl) (fun i => ⟨0,rfl,by rw [Int.zero_add];exact to_carry (err i)⟩)

theorem exclusions (b : Reader C D k d) (l : d.Point) (z : b.V) :
    Mix.Small (fun r => b.veto r l z) 69 :=
  b.chart.make.loss (radix_ok d.pos) l z

end GSH.Stages.Reader
