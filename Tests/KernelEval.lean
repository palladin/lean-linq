import LeanLinq

/-! The kernel evaluates the query compiler, so a proof can pin compiled SQL
with `decide +kernel`. These fail if the compiler calls a function the kernel
gets stuck on, such as `toString` for a number or `String.intercalate`. -/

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

def page := Query.from' (ts := C) orgs |>.limit 10 |>.offset 20

set_option maxRecDepth 100000

example : (adults.toSql .postgres).sql =
    "SELECT \"a0\".\"Id\" AS \"Id\", \"a1\".\"Title\" AS \"Org\" FROM \"Users\" \"a0\" INNER JOIN \"Orgs\" \"a1\" ON (\"a0\".\"Org\" = \"a1\".\"Id\") WHERE (\"a1\".\"Id\" = :org) AND (\"a0\".\"Age\" > :p1) ORDER BY \"a0\".\"Name\" ASC NULLS FIRST" := by
  decide +kernel

example : (adults.toSqlChecked .postgres).toOption.isSome = true := by decide +kernel

example : (page.toSql .sqlite).sql =
    "SELECT \"a0\".\"Id\" AS \"Id\", \"a0\".\"Title\" AS \"Title\" FROM \"Orgs\" \"a0\" LIMIT 10 OFFSET 20" := by
  decide +kernel

example : (page.toSql .sqlServer).sql =
    "SELECT [a0].[Id] AS [Id], [a0].[Title] AS [Title] FROM [Orgs] [a0] ORDER BY (SELECT NULL) OFFSET 20 ROWS FETCH NEXT 10 ROWS ONLY" := by
  decide +kernel

/-! The helpers agree with the functions they stand in for. -/

#guard [0, 7, 10, 99, 100, 18446744073709551615].all fun n => Text.nat n == toString n
#guard [0, 5, -1, -10, -4096].all fun (i : Int) => Text.int i == toString i
#guard [[], ["a"], ["a", "b"], ["", "", "c"]].all fun parts =>
  Text.join ", " parts == String.intercalate ", " parts
#guard ["", "a\"b", "\"\"", "plain"].all fun s =>
  Text.replaceChar s '"' "\"\"" == s.replace "\"" "\"\""
#guard Text.natOfDigits? "120".toList 0 == some 120
#guard Text.natOfDigits? "1x".toList 0 == none

end KernelEval
