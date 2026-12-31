def canonical(x, y, z, heading):
    """Quotient by signed permutations of y,z fixing the first ray +x."""
    if abs(heading) == 1:
        s, w = sorted((abs(y), abs(z)))
        return x, s, w, heading
    if abs(heading) == 2:
        return x, y if heading == 2 else -y, abs(z), 2
    return x, z if heading == 3 else -z, abs(y), 2
