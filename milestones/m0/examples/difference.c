/*@ contract Byte.distance; @*/
int byte_distance(unsigned char a, unsigned char b)
{
    int d = (int)a - (int)b;
    return d < 0 ? -d : d;
}
