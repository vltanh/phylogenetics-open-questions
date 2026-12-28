using PhyloNetworks, QuartetNetworkGoodnessFit, Test

function network(paired)
    t = log(2.0)
    descendant = paired ? "(E1:$t,E2:$t)" : "E"
    return readnewick("(((#H1:$t::0.25,A:$t):$t,(#H2:$t::0.4,B:$t):$t):$t," *
                      "((($descendant:$t)#H1:$t::0.75,C:$t):$t,((F:$t)#H2:$t::0.6,D:$t):$t):$t);")
end

function ratio(x)
    a, b = split(x, '/')
    return parse(Int, a) / parse(Int, b)
end

function expected(name, rho)
    result = Dict{NTuple{4,Int}, Vector{Float64}}()
    for line in eachline(joinpath(@__DIR__, "reference.tsv"))
        columns = split(line, '\t')
        if columns[1] == name && parse(Int, columns[2]) == rho
            key = Tuple(parse.(Int, columns[3:6]))
            @test !haskey(result, key)
            result[key] = ratio.(columns[7:9])
        end
    end
    return result
end

for (name, labels) in (("single", ["A", "B", "C", "D", "E", "F"]),
                       ("paired", ["A", "B", "C", "D", "E1", "E2", "F"]))
    for rho in (0.0, 1.0)
        net = network(name == "paired")
        rows, taxa = network_expectedCF(net; inheritancecorrelation=rho, showprogressbar=false)
        @test taxa == labels
        target = expected(name, rho)
        @test length(target) == length(rows) == binomial(length(labels), 4)
        for row in rows
            key = Tuple(row.taxonnumber)
            @test haskey(target, key)
            @test isapprox(collect(row.data), pop!(target, key); atol=1e-12, rtol=1e-10)
        end
        @test isempty(target)
    end
end
println("The pinned Julia evaluator agrees with the exact forest probabilities.")
