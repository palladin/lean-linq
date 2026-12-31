module

import LeanLinq
meta import LeanLinq

/-! The kernel evaluates the query compiler from inside a module, so a
downstream proof can pin compiled SQL with `decide +kernel`. A module's kernel
unfolds only exposed definitions. So these fail if the compiler calls a core
function whose body isn't exposed, such as `toString` for a number or
`String.intercalate`, or one the kernel gets stuck on, such as `String.replace`. -/

namespace KernelEval
open LeanLinq

abbrev Users : Schema :=
  [("Id", .int), ("Name", .string), ("Org", .int), ("Age", .null .int)]
abbrev Orgs : Schema := [("Id", .int), ("Title", .string)]
abbrev C : Ctx :=
  { tables := [("Users", Users), ("Orgs", Orgs)], params := [("org", .int)] }
def users : Table "Users" Users := ⟨⟩
def orgs : Table "Orgs" Orgs := ⟨⟩

def adults := query! C {
  from u in users
  join o in orgs on u["Org"] ==. o["Id"]
  where o["Id"] ==. SqlExpr.param "org"
  where u["Age"] >. 18
  orderBy u["Name"].asc
  select ![u["Id"].as "Id", o["Title"].as "Org"]
}

example : (adults.toSql .postgres).sql =
    "SELECT \"a0\".\"Id\" AS \"Id\", \"a1\".\"Title\" AS \"Org\" FROM \"Users\" \"a0\" INNER JOIN \"Orgs\" \"a1\" ON (\"a0\".\"Org\" = \"a1\".\"Id\") WHERE (\"a1\".\"Id\" = :org) AND (\"a0\".\"Age\" > :p1) ORDER BY \"a0\".\"Name\" ASC NULLS FIRST" := by
  decide +kernel

example : (adults.toSqlChecked .postgres).toOption.isSome = true := by decide +kernel

def byIds := Query.from' (ts := C) orgs
  |>.where' (fun o => o["Id"].inValues [2, 5, 9])

example : (byIds.toSql .postgres).sql =
    "SELECT \"a0\".\"Id\" AS \"Id\", \"a0\".\"Title\" AS \"Title\" FROM \"Orgs\" \"a0\" WHERE \"a0\".\"Id\" IN (:p0, :p1, :p2)" := by
  decide +kernel

def page := Query.from' (ts := C) orgs |>.limit 10 |>.offset 20

example : (page.toSql .sqlite).sql =
    "SELECT \"a0\".\"Id\" AS \"Id\", \"a0\".\"Title\" AS \"Title\" FROM \"Orgs\" \"a0\" LIMIT 10 OFFSET 20" := by
  decide +kernel

example : (page.toSql .sqlServer).sql =
    "SELECT [a0].[Id] AS [Id], [a0].[Title] AS [Title] FROM [Orgs] [a0] ORDER BY (SELECT NULL) OFFSET 20 ROWS FETCH NEXT 10 ROWS ONLY" := by
  decide +kernel

def empty := Query.from' (ts := C) orgs |>.limit 0

example : (empty.toSql .sqlServer).sql =
    "SELECT TOP (0) [a1].[Id] AS [Id], [a1].[Title] AS [Title] FROM (SELECT [a0].[Id] AS [Id], [a0].[Title] AS [Title] FROM [Orgs] [a0] ORDER BY (SELECT NULL) OFFSET 0 ROWS FETCH NEXT 1 ROWS ONLY) [a1]" := by
  decide +kernel

example : (page.toSql .mysql).sql =
    "SELECT `a0`.`Id` AS `Id`, `a0`.`Title` AS `Title` FROM `Orgs` `a0` LIMIT 10 OFFSET 20" := by
  decide +kernel

/-! The helpers agree with the functions they stand in for. -/

#guard [0, 7, 10, 99, 100, 18446744073709551615].all fun n => Text.nat n == toString n
#guard [0, 5, -1, -10, -4096].all fun (i : Int) => Text.int i == toString i
#guard [[], ["a"], ["a", "b"], ["", "", "c"]].all fun parts =>
  Text.join ", " parts == String.intercalate ", " parts
#guard ["", "a\"b", "\"\"", "plain", "a]b`c", "]]", "é\"😀"].all fun s =>
  Text.replaceChar s '"' "\"\"" == s.replace "\"" "\"\"" &&
    Text.replaceChar s ']' "]]" == s.replace "]" "]]" &&
    Text.replaceChar s '`' "``" == s.replace "`" "``"
#guard [DateUnit.day, .month, .year].all fun u => u.upperName == u.token.toUpper
#guard Text.natOfDigits? "120".toList 0 == some 120
#guard Text.natOfDigits? "1x".toList 0 == none
#guard Text.natOfDigits? "010".toList 0 == some 10
-- `String.toNat?` reads `1_0` as 10. No alias the compiler makes holds a `_`.
#guard Text.natOfDigits? "1_0".toList 0 == none

end KernelEval
