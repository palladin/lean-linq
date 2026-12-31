module

@[expose] public section

/-! Text building blocks the compiler uses, written by structural recursion.

A proof in a downstream module can then check compiled SQL by evaluation:
`example : q.toSql.sql = "…" := by decide +kernel`. Inside a module the kernel
unfolds only definitions whose bodies are exposed. Core doesn't expose
`toString` for numbers, `String.intercalate`, `String.toUpper` or
`String.startsWith`, and `String.replace` and `String.toNat?` get stuck in any
file. These helpers are exposed and give the same text.

The query builders must also expose their bodies. Grouped queries built
with `groupBy` still use private representations in `LeanLinq.Core.Grouped`,
so their SQL cannot be checked this way. -/

namespace LeanLinq.Text

/-- The character of one decimal digit. -/
def digit : Nat → Char
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3' | 4 => '4'
  | 5 => '5' | 6 => '6' | 7 => '7' | 8 => '8' | _ => '9'

/-- The decimal digits of `n` before `acc`. `fuel` bounds the recursion and
`n + 1` is always enough. -/
def digits : (fuel : Nat) → (n : Nat) → (acc : List Char) → List Char
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      let acc := digit (n % 10) :: acc
      if n / 10 = 0 then acc else digits fuel (n / 10) acc

/-- `n` in decimal, the text of `toString n`. -/
def nat (n : Nat) : String := String.ofList (digits (n + 1) n [])

/-- `i` in decimal, the text of `toString i`. -/
def int : Int → String
  | .ofNat n => nat n
  | .negSucc n => "-" ++ nat (n + 1)

/-- `parts` with `sep` between them, the text of `String.intercalate sep parts`.
Folding left lets the runtime reuse the accumulator for large SQL `IN` lists. -/
def join (sep : String) : List String → String
  | [] => ""
  | part :: rest => rest.foldl (fun acc item => acc ++ sep ++ item) part

/-- `s` with each `c` replaced by `to`. -/
def replaceChar (s : String) (c : Char) (to : String) : String :=
  String.ofList (s.toList.flatMap fun x => if x == c then to.toList else [x])

/-- The value of one decimal digit. -/
def digitValue? (c : Char) : Option Nat :=
  if c == '0' then some 0 else if c == '1' then some 1 else if c == '2' then some 2
  else if c == '3' then some 3 else if c == '4' then some 4 else if c == '5' then some 5
  else if c == '6' then some 6 else if c == '7' then some 7 else if c == '8' then some 8
  else if c == '9' then some 9 else none

/-- The number that the decimal digits `cs` spell after `acc`, or `none` for any
other character. Unlike `String.toNat?` it takes no `_` between digits. -/
def natOfDigits? : (cs : List Char) → (acc : Nat) → Option Nat
  | [], acc => some acc
  | c :: cs, acc => (digitValue? c).bind fun d => natOfDigits? cs (acc * 10 + d)

end LeanLinq.Text
